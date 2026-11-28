module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.box12184_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.box12184_6_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.box12184_6_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.box12184_6_gram38

/-! # Gram checks for row 12184 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_6_gram24 : Tree 12 := .split 0 0x0 0 5 (159796477886776) box12184_6_gram25 box12184_6_gram38
private theorem box12184_6_gram24_checked : box12184_6_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram24_run box12184_6_gram24_left_eq box12184_6_gram24_right_eq box12184_6_gram25_checked box12184_6_gram38_checked

def box12184_6_gram8 : Tree 12 := .split 3 0xa05260525120 0 7 (115447380884958) box12184_6_gram9 box12184_6_gram24
private theorem box12184_6_gram8_checked : box12184_6_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram8_run box12184_6_gram8_left_eq box12184_6_gram8_right_eq box12184_6_gram9_checked box12184_6_gram24_checked

def box12184_6_gram0 : Tree 12 := .split 10 0x321021303210a2b5b26565b22130321053a782b6 0 5 (113219021286510) box12184_6_gram1 box12184_6_gram8
private theorem box12184_6_gram0_checked : box12184_6_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_start = true :=
  Tree.checkToFrom_split_eq box12184_6_gram0_run box12184_6_gram0_left_eq box12184_6_gram0_right_eq box12184_6_gram1_checked box12184_6_gram8_checked

def box12184_6 : CoherenceTree 12 := .box box12184_6_gram0

theorem box12184_6_checked : box12184_6.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12184_6_gram0)
    box12184_6_start_eq box12184_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
