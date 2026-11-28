module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11.box26369_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11.box26369_11_gram20

/-! # Gram checks for row 26369 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26369_11_gram0 : Tree 12 := .split 5 0x549391539043a8b28531 0 7 (116858542213402) box26369_11_gram1 box26369_11_gram20
private theorem box26369_11_gram0_checked : box26369_11_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_start = true :=
  Tree.checkToFrom_split_eq box26369_11_gram0_run box26369_11_gram0_left_eq box26369_11_gram0_right_eq box26369_11_gram1_checked box26369_11_gram20_checked

def box26369_11 : CoherenceTree 12 := .box box26369_11_gram0

theorem box26369_11_checked : box26369_11.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26369_11_gram0)
    box26369_11_start_eq box26369_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
