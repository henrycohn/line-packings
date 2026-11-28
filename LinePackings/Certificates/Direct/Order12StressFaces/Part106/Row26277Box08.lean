module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.box26277_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.box26277_8_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.box26277_8_gram24

/-! # Gram checks for row 26277 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_8_gram6 : Tree 12 := .split 0 0x0 0 11 (139824077563552) box26277_8_gram7 box26277_8_gram24
private theorem box26277_8_gram6_checked : box26277_8_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram6_run box26277_8_gram6_left_eq box26277_8_gram6_right_eq box26277_8_gram7_checked box26277_8_gram24_checked

def box26277_8_gram0 : Tree 12 := .split 5 0x71538531502154702150 0 11 (72535348826196) box26277_8_gram1 box26277_8_gram6
private theorem box26277_8_gram0_checked : box26277_8_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_start = true :=
  Tree.checkToFrom_split_eq box26277_8_gram0_run box26277_8_gram0_left_eq box26277_8_gram0_right_eq box26277_8_gram1_checked box26277_8_gram6_checked

def box26277_8 : CoherenceTree 12 := .box box26277_8_gram0

theorem box26277_8_checked : box26277_8.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26277_8_gram0)
    box26277_8_start_eq box26277_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
