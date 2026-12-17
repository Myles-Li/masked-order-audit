"""Emit optimal fixed orders as JSON. No third-party dependencies."""
import argparse
import json


def parameters(n, h):
    if n < 1 or h < 0:
        raise ValueError("need n >= 1 and h >= 0")
    return min(h+1, n-1)


def width(n, h, anchor=False):
    D = parameters(n, h)
    return (int(n == 1 and not anchor) +
            sum(min(d, n-d) for d in range(1+anchor, D+1)))


def tiles(n, d, r):
    """One-based output, zero-based suffix offset r."""
    out = [1]
    i = 0
    while i < n-1:
        length = d if i % d == r and i+d < n else 1
        out.extend(range(i+3, i+length+2))
        out.append(i+2)
        i += length
    return tuple(out)


def orders(n, h, anchor=False, masks=False):
    D = parameters(n, h)
    if n == 1:
        if not anchor:
            yield (1,)
    elif masks:
        if anchor and D < 2:
            return
        # Take the longest legal block even at the truncated right boundary.
        for r in range(min(D, n-1-anchor)):
            out = list(range(1, r+2))
            for i in range(2+r, n+1, D):
                out.extend(range(i+1, min(i+D, n+1)))
                out.append(i)
            yield tuple(out)
    else:
        for d in range(1+anchor, D+1):
            for r in range(min(d, n-d)):
                yield tiles(n, d, r)


def summary(n, h, anchor=False):
    D = parameters(n, h)
    W = width(n, h, anchor)
    masks = 1 + sum(n-d for d in range(1, D+1))
    return dict(n=n, h=h, anchor=anchor, sharp_factor=W, score_orders=W,
                mask_orders=(min(D, n-1-anchor) if n > 1 else 1) if W else 0,
                relevant_masks=(masks-2*anchor) if W else 0)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('h', type=int, help='1 for A, n or larger for B')
    p.add_argument('--anchor', action='store_true', help='reference is the model L2R law')
    p.add_argument('--masks', action='store_true', help='collect all-position outputs, not scores')
    p.add_argument('--counts', action='store_true')
    args = p.parse_args()
    info = summary(args.n, args.h, args.anchor)
    if not args.counts:
        info['interface'] = 'all positions' if args.masks else 'whole-order KL'
        info['orders'] = list(orders(args.n, args.h, args.anchor, args.masks))
    print(json.dumps(info, indent=2))
