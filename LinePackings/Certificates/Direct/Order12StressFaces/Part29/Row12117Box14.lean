module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.box12117_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.box12117_14_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.box12117_14_gram12

/-! # Gram checks for row 12117 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12117_14_gram8 : Tree 12 := .split 0 0x0 5 11 (-115255590705930) box12117_14_gram9 box12117_14_gram12
private theorem box12117_14_gram8_checked : box12117_14_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram8_run box12117_14_gram8_left_eq box12117_14_gram8_right_eq box12117_14_gram9_checked box12117_14_gram12_checked

def box12117_14_gram0 : Tree 12 := .split 14 0x213032107083817374a687b321303210a7b8b3877496a96440315120 5 9 (-115280204358798) box12117_14_gram1 box12117_14_gram8
private theorem box12117_14_gram0_checked : box12117_14_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_start = true :=
  Tree.checkToFrom_split_eq box12117_14_gram0_run box12117_14_gram0_left_eq box12117_14_gram0_right_eq box12117_14_gram1_checked box12117_14_gram8_checked

def box12117_14 : CoherenceTree 12 := .box box12117_14_gram0

theorem box12117_14_checked : box12117_14.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12117_14_gram0)
    box12117_14_start_eq box12117_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
