module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.box30300_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.box30300_0_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.box30300_0_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.box30300_0_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.box30300_0_gram92

/-! # Gram checks for row 30300 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_0_gram1 : Tree 12 := .split 0 0x0 5 6 (104655974848984) box30300_0_gram2 box30300_0_gram35
private theorem box30300_0_gram1_checked : box30300_0_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram1_run box30300_0_gram1_left_eq box30300_0_gram1_right_eq box30300_0_gram2_checked box30300_0_gram35_checked

def box30300_0_gram61 : Tree 12 := .split 3 0x904140515486 4 5 (147102096241197) box30300_0_gram62 box30300_0_gram87
private theorem box30300_0_gram61_checked : box30300_0_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram61_run box30300_0_gram61_left_eq box30300_0_gram61_right_eq box30300_0_gram62_checked box30300_0_gram87_checked

def box30300_0_gram60 : Tree 12 := .split 6 0xa0525320b465a25450425041 5 6 (77580387341304) box30300_0_gram61 box30300_0_gram92
private theorem box30300_0_gram60_checked : box30300_0_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram60_run box30300_0_gram60_left_eq box30300_0_gram60_right_eq box30300_0_gram61_checked box30300_0_gram92_checked

def box30300_0_gram0 : Tree 12 := .split 4 0x6032326096b8b498 4 5 (108883598559678) box30300_0_gram1 box30300_0_gram60
private theorem box30300_0_gram0_checked : box30300_0_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_start = true :=
  Tree.checkToFrom_split_eq box30300_0_gram0_run box30300_0_gram0_left_eq box30300_0_gram0_right_eq box30300_0_gram1_checked box30300_0_gram60_checked

def box30300_0 : CoherenceTree 12 := .box box30300_0_gram0

theorem box30300_0_checked : box30300_0.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30300_0_gram0)
    box30300_0_start_eq box30300_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
