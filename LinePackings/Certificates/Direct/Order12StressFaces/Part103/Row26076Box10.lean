module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box10.box26076_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box10.box26076_10_gram4

/-! # Gram checks for row 26076 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26076_10_gram0 : Tree 12 := .split 19 0x218080738132703282713210218080738132703282713280321021804210ba53847182712180 0 7 (178827667088511) box26076_10_gram1 box26076_10_gram4
private theorem box26076_10_gram0_checked : box26076_10_gram0.checkToFrom row26076Orientation.signs (fun _ => false) box26076_10_start = true :=
  Tree.checkToFrom_split_eq box26076_10_gram0_run box26076_10_gram0_left_eq box26076_10_gram0_right_eq box26076_10_gram1_checked box26076_10_gram4_checked

def box26076_10 : CoherenceTree 12 := .box box26076_10_gram0

theorem box26076_10_checked : box26076_10.withAngles row26076Pattern row26076Orientation.signs row26076Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26076Pattern) (s := row26076Orientation.signs) (cuts := row26076Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26076_10_gram0)
    box26076_10_start_eq box26076_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
