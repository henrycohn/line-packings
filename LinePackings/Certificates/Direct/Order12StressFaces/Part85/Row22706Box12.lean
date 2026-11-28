module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12.box22706_12_gram90

/-! # Gram checks for row 22706 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_12_gram8 : Tree 12 := .split 2 0xa751a154 0 5 (191504010354591) box22706_12_gram9 box22706_12_gram14
private theorem box22706_12_gram8_checked : box22706_12_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box22706_12_gram8_run box22706_12_gram8_left_eq box22706_12_gram8_right_eq box22706_12_gram9_checked box22706_12_gram14_checked

def box22706_12_gram37 : Tree 12 := .split 9 0x753264903210a7532153a351405121505310 4 5 (104001226337967) box22706_12_gram38 box22706_12_gram45
private theorem box22706_12_gram37_checked : box22706_12_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram37_run box22706_12_gram37_left_eq box22706_12_gram37_right_eq box22706_12_gram38_checked box22706_12_gram45_checked

def box22706_12_gram27 : Tree 12 := .split 3 0xa341a1544351 0 5 (191504010354591) box22706_12_gram28 box22706_12_gram37
private theorem box22706_12_gram27_checked : box22706_12_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram27_run box22706_12_gram27_left_eq box22706_12_gram27_right_eq box22706_12_gram28_checked box22706_12_gram37_checked

def box22706_12_gram7 : Tree 12 := .split 0 0x0 4 5 (93522853647653) box22706_12_gram8 box22706_12_gram27
private theorem box22706_12_gram7_checked : box22706_12_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram7_run box22706_12_gram7_left_eq box22706_12_gram7_right_eq box22706_12_gram8_checked box22706_12_gram27_checked

def box22706_12_gram3 : Tree 12 := .split 1 0xa154 0 5 (174417470780542) box22706_12_gram4 box22706_12_gram7
private theorem box22706_12_gram3_checked : box22706_12_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram3_run box22706_12_gram3_left_eq box22706_12_gram3_right_eq box22706_12_gram4_checked box22706_12_gram7_checked

def box22706_12_gram1 : Tree 12 := .split 13 0x7532321021532130321021532130321021532130321095a42153 4 5 (72566108267025) box22706_12_gram2 box22706_12_gram3
private theorem box22706_12_gram1_checked : box22706_12_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_12_gram1_run box22706_12_gram1_left_eq box22706_12_gram1_right_eq box22706_12_gram2_checked box22706_12_gram3_checked

def box22706_12_gram58 : Tree 12 := .split 4 0xa240a354a1544351 0 5 (191504010354591) box22706_12_gram59 box22706_12_gram64
private theorem box22706_12_gram58_checked : box22706_12_gram58.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box22706_12_gram58_run box22706_12_gram58_left_eq box22706_12_gram58_right_eq box22706_12_gram59_checked box22706_12_gram64_checked

def box22706_12_gram57 : Tree 12 := .split 3 0x6490a0514051 4 5 (133572881916640) box22706_12_gram58 box22706_12_gram77
private theorem box22706_12_gram57_checked : box22706_12_gram57.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram57_run box22706_12_gram57_left_eq box22706_12_gram57_right_eq box22706_12_gram58_checked box22706_12_gram77_checked

def box22706_12_gram53 : Tree 12 := .split 5 0x9541a3416490a1544051 0 5 (174417470780542) box22706_12_gram54 box22706_12_gram57
private theorem box22706_12_gram53_checked : box22706_12_gram53.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box22706_12_gram53_run box22706_12_gram53_left_eq box22706_12_gram53_right_eq box22706_12_gram54_checked box22706_12_gram57_checked

def box22706_12_gram52 : Tree 12 := .split 7 0x2130321043752153439021303210 4 5 (152666164804999) box22706_12_gram53 box22706_12_gram90
private theorem box22706_12_gram52_checked : box22706_12_gram52.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_12_gram52_run box22706_12_gram52_left_eq box22706_12_gram52_right_eq box22706_12_gram53_checked box22706_12_gram90_checked

def box22706_12_gram0 : Tree 12 := .split 12 0x805150315021213032102153857153717351325185312130 4 5 (114479599028282) box22706_12_gram1 box22706_12_gram52
private theorem box22706_12_gram0_checked : box22706_12_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_12_start = true :=
  Tree.checkToFrom_split_eq box22706_12_gram0_run box22706_12_gram0_left_eq box22706_12_gram0_right_eq box22706_12_gram1_checked box22706_12_gram52_checked

def box22706_12 : CoherenceTree 12 := .box box22706_12_gram0

theorem box22706_12_checked : box22706_12.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22706_12_gram0)
    box22706_12_start_eq box22706_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
