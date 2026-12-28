"""Direct string iteration independent of the Lean definitions."""

blocks = ("17508442", "17508842", "17750842", "17550842", "17510842", "17508422")


def step(text):
    return str(2 * int("".join(sorted(text, reverse=True))))


def main():
    text = "1"
    for index in range(1, 1001):
        if index == 14:
            assert text[:8] != blocks[-1]
        if index >= 15:
            assert text == blocks[(index - 15) % 6] + "0" * (index - 13)
        text = step(text)
    assert len(set(blocks)) == 6
    for left, right in zip(blocks, blocks[1:] + blocks[:1]):
        assert step(left) == right + "0"
        print(left, "->", step(left))
    print("Verified the boundary, all six transitions and the orbit through index 1000.")


if __name__ == "__main__":
    main()
