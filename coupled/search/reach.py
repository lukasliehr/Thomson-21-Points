from trees import *


def holes(j, i):
    out = here / "build" / f"tree{j}-{i}"

    def vis(path):
        f = out / ("r" + path)
        if not f.exists():
            yield path
            return
        n = json.loads(f.read_text())
        if n[0] == "B":
            yield from vis(path + "0")
            yield from vis(path + "1")

    return list(vis(""))


if __name__ == "__main__":
    for j, i in menu():
        if len(patterns[str(j)]["changes"][i]) >= 4:
            z = holes(j, i)
            if z:
                print(j, i, patterns[str(j)]["changes"][i], z[:18])
