module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10.box22008_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10.box22008_10_gram58

/-! # Gram checks for row 22008 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22008_10_gram0 : Tree 12 := .split 11 0x805150212130321021533210b3a97385215321303210 1 11 (114730453519724) box22008_10_gram1 box22008_10_gram58
private theorem box22008_10_gram0_checked : box22008_10_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_start = true :=
  Tree.checkToFrom_split_eq box22008_10_gram0_run box22008_10_gram0_left_eq box22008_10_gram0_right_eq box22008_10_gram1_checked box22008_10_gram58_checked

def box22008_10 : CoherenceTree 12 := .box box22008_10_gram0

theorem box22008_10_checked : box22008_10.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22008_10_gram0)
    box22008_10_start_eq box22008_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
