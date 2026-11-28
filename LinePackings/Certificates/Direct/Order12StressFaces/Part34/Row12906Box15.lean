module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box15.box12906_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box15.box12906_15_gram8

/-! # Gram checks for row 12906 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12906_15_gram0 : Tree 12 := .split 14 0x2130321042a992a6a29665922130321092a621303210829561a4a564 0 6 (119787614801520) box12906_15_gram1 box12906_15_gram8
private theorem box12906_15_gram0_checked : box12906_15_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_start = true :=
  Tree.checkToFrom_split_eq box12906_15_gram0_run box12906_15_gram0_left_eq box12906_15_gram0_right_eq box12906_15_gram1_checked box12906_15_gram8_checked

def box12906_15 : CoherenceTree 12 := .box box12906_15_gram0

theorem box12906_15_checked : box12906_15.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12906_15_gram0)
    box12906_15_start_eq box12906_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
