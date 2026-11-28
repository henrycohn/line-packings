module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05.box26277_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05.box26277_5_gram4

/-! # Gram checks for row 26277 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_5_gram0 : Tree 12 := .split 5 0x71538531502154702150 0 11 (67704564097352) box26277_5_gram1 box26277_5_gram4
private theorem box26277_5_gram0_checked : box26277_5_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_start = true :=
  Tree.checkToFrom_split_eq box26277_5_gram0_run box26277_5_gram0_left_eq box26277_5_gram0_right_eq box26277_5_gram1_checked box26277_5_gram4_checked

def box26277_5 : CoherenceTree 12 := .box box26277_5_gram0

theorem box26277_5_checked : box26277_5.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26277_5_gram0)
    box26277_5_start_eq box26277_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
