"""逐条列出能回到起点的收款顺序，并找出第一次欠账的拍次。"""
import argparse
from itertools import combinations


def replay(steps, reserve):
    # 两人最终都回到起点，等价于每人获得一半的收入次数。
    for indices in combinations(range(steps), steps // 2):
        chosen = set(indices)
        path = "".join("甲" if i in chosen else "乙" for i in range(steps))
        a = b = reserve
        for beat, who in enumerate(path, 1):
            change = 1 if who == "甲" else -1
            a += change
            b -= change
            if min(a, b) < 0:
                yield path, beat
                break
        else:
            yield path, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int, help="偶数拍，枚举示例限 2 至 20")
    parser.add_argument("reserve", type=int, help="每人初始储备，非负整数")
    parser.add_argument("--show", action="store_true", help="逐条显示收款顺序")
    args = parser.parse_args()
    if not 2 <= args.steps <= 20 or args.steps % 2 or args.reserve < 0:
        parser.error("请给出 2 到 20 之间的偶数拍和非负储备。")
    total = passed = 0
    for path, failed in replay(args.steps, args.reserve):
        total += 1
        passed += failed is None
        if args.show:
            print(path, "通过" if failed is None else f"第 {failed} 拍首次欠账")
    print(f"只看终点 {total}，逐拍通过 {passed}，途中欠账 {total - passed}")


if __name__ == "__main__":
    main()
