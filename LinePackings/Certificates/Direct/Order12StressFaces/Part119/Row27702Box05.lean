module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.box27702_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.box27702_5_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.box27702_5_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.box27702_5_gram68

/-! # Gram checks for row 27702 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_5_gram31 : Tree 12 := .split 0 0x0 1 11 (62299897151799) box27702_5_gram32 box27702_5_gram39
private theorem box27702_5_gram31_checked : box27702_5_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram31_run box27702_5_gram31_left_eq box27702_5_gram31_right_eq box27702_5_gram32_checked box27702_5_gram39_checked

def box27702_5_gram1 : Tree 12 := .split 0 0x0 3 11 (-125253412774623) box27702_5_gram2 box27702_5_gram31
private theorem box27702_5_gram1_checked : box27702_5_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram1_run box27702_5_gram1_left_eq box27702_5_gram1_right_eq box27702_5_gram2_checked box27702_5_gram31_checked

def box27702_5_gram0 : Tree 12 := .split 17 0xb296321092b6b2962130321092b6b2962130321092b6b2962130321092b6b386b041 1 11 (105616240065913) box27702_5_gram1 box27702_5_gram68
private theorem box27702_5_gram0_checked : box27702_5_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_start = true :=
  Tree.checkToFrom_split_eq box27702_5_gram0_run box27702_5_gram0_left_eq box27702_5_gram0_right_eq box27702_5_gram1_checked box27702_5_gram68_checked

def box27702_5 : CoherenceTree 12 := .box box27702_5_gram0

theorem box27702_5_checked : box27702_5.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27702_5_gram0)
    box27702_5_start_eq box27702_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
