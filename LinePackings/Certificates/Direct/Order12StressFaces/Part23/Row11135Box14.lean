module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box14.box11135_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box14.box11135_14_gram14

/-! # Gram checks for row 11135 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11135_14_gram0 : Tree 12 := .split 6 0xb26565b285b6b265a0427261 3 6 (114113075241424) box11135_14_gram1 box11135_14_gram14
private theorem box11135_14_gram0_checked : box11135_14_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_14_start = true :=
  Tree.checkToFrom_split_eq box11135_14_gram0_run box11135_14_gram0_left_eq box11135_14_gram0_right_eq box11135_14_gram1_checked box11135_14_gram14_checked

def box11135_14 : CoherenceTree 12 := .box box11135_14_gram0

theorem box11135_14_checked : box11135_14.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11135_14_gram0)
    box11135_14_start_eq box11135_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
