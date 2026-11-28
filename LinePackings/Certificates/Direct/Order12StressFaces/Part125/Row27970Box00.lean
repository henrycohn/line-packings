module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.box27970_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.box27970_0_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.box27970_0_gram56

/-! # Gram checks for row 27970 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_0_gram1 : Tree 12 := .split 0 0x0 3 11 (-108883598559678) box27970_0_gram2 box27970_0_gram31
private theorem box27970_0_gram1_checked : box27970_0_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram1_run box27970_0_gram1_left_eq box27970_0_gram1_right_eq box27970_0_gram2_checked box27970_0_gram31_checked

def box27970_0_gram0 : Tree 12 := .split 12 0x3210213032102130321021303210a093213061b8a3958271 1 11 (108883598559678) box27970_0_gram1 box27970_0_gram56
private theorem box27970_0_gram0_checked : box27970_0_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_start = true :=
  Tree.checkToFrom_split_eq box27970_0_gram0_run box27970_0_gram0_left_eq box27970_0_gram0_right_eq box27970_0_gram1_checked box27970_0_gram56_checked

def box27970_0 : CoherenceTree 12 := .box box27970_0_gram0

theorem box27970_0_checked : box27970_0.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27970_0_gram0)
    box27970_0_start_eq box27970_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
