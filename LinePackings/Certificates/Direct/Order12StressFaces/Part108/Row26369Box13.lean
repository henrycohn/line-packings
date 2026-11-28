module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13.box26369_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13.box26369_13_gram26

/-! # Gram checks for row 26369 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26369_13_gram0 : Tree 12 := .split 4 0x549391539043a8b2 0 7 (118321138968950) box26369_13_gram1 box26369_13_gram26
private theorem box26369_13_gram0_checked : box26369_13_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_start = true :=
  Tree.checkToFrom_split_eq box26369_13_gram0_run box26369_13_gram0_left_eq box26369_13_gram0_right_eq box26369_13_gram1_checked box26369_13_gram26_checked

def box26369_13 : CoherenceTree 12 := .box box26369_13_gram0

theorem box26369_13_checked : box26369_13.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26369_13_gram0)
    box26369_13_start_eq box26369_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
