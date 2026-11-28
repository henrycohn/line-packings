module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.box21991_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.box21991_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.box21991_12_gram16

/-! # Gram checks for row 21991 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21991_12_gram4 : Tree 12 := .split 5 0x50212130321082a7a253 0 8 (148429061917799) box21991_12_gram5 box21991_12_gram16
private theorem box21991_12_gram4_checked : box21991_12_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram4_run box21991_12_gram4_left_eq box21991_12_gram4_right_eq box21991_12_gram5_checked box21991_12_gram16_checked

def box21991_12_gram0 : Tree 12 := .split 17 0x805150212130321071852153321097bab3a9a5b785b7a58773852153946021303210 0 7 (135426574732754) box21991_12_gram1 box21991_12_gram4
private theorem box21991_12_gram0_checked : box21991_12_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_start = true :=
  Tree.checkToFrom_split_eq box21991_12_gram0_run box21991_12_gram0_left_eq box21991_12_gram0_right_eq box21991_12_gram1_checked box21991_12_gram4_checked

def box21991_12 : CoherenceTree 12 := .box box21991_12_gram0

theorem box21991_12_checked : box21991_12.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21991_12_gram0)
    box21991_12_start_eq box21991_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
