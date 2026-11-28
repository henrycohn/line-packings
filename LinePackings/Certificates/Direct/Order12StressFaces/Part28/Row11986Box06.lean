module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06.box11986_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06.box11986_6_gram10

/-! # Gram checks for row 11986 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_6_gram0 : Tree 12 := .split 8 0x2130a053b5a8a3855173b07240313270 0 10 (58244882734867) box11986_6_gram1 box11986_6_gram10
private theorem box11986_6_gram0_checked : box11986_6_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_start = true :=
  Tree.checkToFrom_split_eq box11986_6_gram0_run box11986_6_gram0_left_eq box11986_6_gram0_right_eq box11986_6_gram1_checked box11986_6_gram10_checked

def box11986_6 : CoherenceTree 12 := .box box11986_6_gram0

theorem box11986_6_checked : box11986_6.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11986_6_gram0)
    box11986_6_start_eq box11986_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
