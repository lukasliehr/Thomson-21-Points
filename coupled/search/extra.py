from collect import take, here
import assemble


def gather():
    items = [take(j, i) for j, i in [(8, 14), (3, 146), (3, 173), (7, 35), (8, 35)]]
    assert all(items)
    assemble.save(here / "extra.xz", items)


if __name__ == "__main__":
    gather()
