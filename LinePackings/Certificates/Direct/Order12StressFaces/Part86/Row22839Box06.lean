module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.box22839_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.box22839_6_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.box22839_6_gram66

/-! # Gram checks for row 22839 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_6_gram30 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (160910657686000) box22839_6_gram31 box22839_6_gram66
private theorem box22839_6_gram30_checked : box22839_6_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram30_run box22839_6_gram30_left_eq box22839_6_gram30_right_eq box22839_6_gram31_checked box22839_6_gram66_checked

def box22839_6_gram0 : Tree 12 := .split 10 0x98a3a39898a3b8a9a09385715371735185316490 4 5 (115447380884958) box22839_6_gram1 box22839_6_gram30
private theorem box22839_6_gram0_checked : box22839_6_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_start = true :=
  Tree.checkToFrom_split_eq box22839_6_gram0_run box22839_6_gram0_left_eq box22839_6_gram0_right_eq box22839_6_gram1_checked box22839_6_gram30_checked

def box22839_6 : CoherenceTree 12 := .box box22839_6_gram0

theorem box22839_6_checked : box22839_6.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22839_6_gram0)
    box22839_6_start_eq box22839_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
