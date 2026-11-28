module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box11.box26076_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box11.box26076_11_gram4

/-! # Gram checks for row 26076 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26076_11_gram0 : Tree 12 := .split 3 0xba5384714290 0 7 (179220962093784) box26076_11_gram1 box26076_11_gram4
private theorem box26076_11_gram0_checked : box26076_11_gram0.checkToFrom row26076Orientation.signs (fun _ => false) box26076_11_start = true :=
  Tree.checkToFrom_split_eq box26076_11_gram0_run box26076_11_gram0_left_eq box26076_11_gram0_right_eq box26076_11_gram1_checked box26076_11_gram4_checked

def box26076_11 : CoherenceTree 12 := .box box26076_11_gram0

theorem box26076_11_checked : box26076_11.withAngles row26076Pattern row26076Orientation.signs row26076Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26076Pattern) (s := row26076Orientation.signs) (cuts := row26076Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26076_11_gram0)
    box26076_11_start_eq box26076_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
