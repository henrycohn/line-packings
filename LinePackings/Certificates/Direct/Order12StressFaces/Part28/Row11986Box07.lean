module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07.box11986_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07.box11986_7_gram8

/-! # Gram checks for row 11986 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_7_gram0 : Tree 12 := .split 8 0x2130a053b5a8a3855173b07240313270 0 10 (59336774274009) box11986_7_gram1 box11986_7_gram8
private theorem box11986_7_gram0_checked : box11986_7_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_start = true :=
  Tree.checkToFrom_split_eq box11986_7_gram0_run box11986_7_gram0_left_eq box11986_7_gram0_right_eq box11986_7_gram1_checked box11986_7_gram8_checked

def box11986_7 : CoherenceTree 12 := .box box11986_7_gram0

theorem box11986_7_checked : box11986_7.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11986_7_gram0)
    box11986_7_start_eq box11986_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
