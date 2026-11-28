module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.box30498_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.box30498_0_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.box30498_0_gram46

/-! # Gram checks for row 30498 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_0_gram12 : Tree 12 := .split 0 0x0 5 10 (102021719629092) box30498_0_gram13 box30498_0_gram46
private theorem box30498_0_gram12_checked : box30498_0_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram12_run box30498_0_gram12_left_eq box30498_0_gram12_right_eq box30498_0_gram13_checked box30498_0_gram46_checked

def box30498_0_gram0 : Tree 12 := .split 2 0x54979574 2 10 (-108883598559678) box30498_0_gram1 box30498_0_gram12
private theorem box30498_0_gram0_checked : box30498_0_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_start = true :=
  Tree.checkToFrom_split_eq box30498_0_gram0_run box30498_0_gram0_left_eq box30498_0_gram0_right_eq box30498_0_gram1_checked box30498_0_gram12_checked

def box30498_0 : CoherenceTree 12 := .box box30498_0_gram0

theorem box30498_0_checked : box30498_0.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30498_0_gram0)
    box30498_0_start_eq box30498_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
