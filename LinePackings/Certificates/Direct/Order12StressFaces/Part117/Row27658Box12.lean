module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram174
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.box27658_12_gram208

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_12_gram17 : Tree 12 := .split 15 0x21303210b083507353415021435021303210b38450212130807332707310 1 7 (-122292426060317) box27658_12_gram18 box27658_12_gram25
private theorem box27658_12_gram17_checked : box27658_12_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram17_run box27658_12_gram17_left_eq box27658_12_gram17_right_eq box27658_12_gram18_checked box27658_12_gram25_checked

def box27658_12_gram16 : Tree 12 := .split 2 0x54714371 0 7 (68609949921645) box27658_12_gram17 box27658_12_gram30
private theorem box27658_12_gram16_checked : box27658_12_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram16_run box27658_12_gram16_left_eq box27658_12_gram16_right_eq box27658_12_gram17_checked box27658_12_gram30_checked

def box27658_12_gram10 : Tree 12 := .split 1 0x8071 1 7 (-129450612967958) box27658_12_gram11 box27658_12_gram16
private theorem box27658_12_gram10_checked : box27658_12_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram10_run box27658_12_gram10_left_eq box27658_12_gram10_right_eq box27658_12_gram11_checked box27658_12_gram16_checked

def box27658_12_gram2 : Tree 12 := .split 2 0x95749740 0 7 (54602687109249) box27658_12_gram3 box27658_12_gram10
private theorem box27658_12_gram2_checked : box27658_12_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram2_run box27658_12_gram2_left_eq box27658_12_gram2_right_eq box27658_12_gram3_checked box27658_12_gram10_checked

def box27658_12_gram1 : Tree 12 := .split 7 0x9741713091749173827173517041 0 7 (82617212734041) box27658_12_gram2 box27658_12_gram37
private theorem box27658_12_gram1_checked : box27658_12_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram1_run box27658_12_gram1_left_eq box27658_12_gram1_right_eq box27658_12_gram2_checked box27658_12_gram37_checked

def box27658_12_gram57 : Tree 12 := .split 3 0x547143718271 0 7 (81044925914454) box27658_12_gram58 box27658_12_gram67
private theorem box27658_12_gram57_checked : box27658_12_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram57_run box27658_12_gram57_left_eq box27658_12_gram57_right_eq box27658_12_gram58_checked box27658_12_gram67_checked

def box27658_12_gram56 : Tree 12 := .split 0 0x0 1 7 (-104065979444149) box27658_12_gram57 box27658_12_gram78
private theorem box27658_12_gram56_checked : box27658_12_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram56_run box27658_12_gram56_left_eq box27658_12_gram56_right_eq box27658_12_gram57_checked box27658_12_gram78_checked

def box27658_12_gram55 : Tree 12 := .split 1 0x8071 0 7 (91936278800453) box27658_12_gram56 box27658_12_gram93
private theorem box27658_12_gram55_checked : box27658_12_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram55_run box27658_12_gram55_left_eq box27658_12_gram55_right_eq box27658_12_gram56_checked box27658_12_gram93_checked

def box27658_12_gram134 : Tree 12 := .split 1 0x8071 1 7 (-81929460027095) box27658_12_gram135 box27658_12_gram154
private theorem box27658_12_gram134_checked : box27658_12_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram114_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram134_run box27658_12_gram134_left_eq box27658_12_gram134_right_eq box27658_12_gram135_checked box27658_12_gram154_checked

def box27658_12_gram114 : Tree 12 := .split 1 0x5471 0 7 (91936278800453) box27658_12_gram115 box27658_12_gram134
private theorem box27658_12_gram114_checked : box27658_12_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram114_run box27658_12_gram114_left_eq box27658_12_gram114_right_eq box27658_12_gram115_checked box27658_12_gram134_checked

def box27658_12_gram54 : Tree 12 := .split 0 0x0 1 7 (-92997719735622) box27658_12_gram55 box27658_12_gram114
private theorem box27658_12_gram54_checked : box27658_12_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram54_run box27658_12_gram54_left_eq box27658_12_gram54_right_eq box27658_12_gram55_checked box27658_12_gram114_checked

def box27658_12_gram40 : Tree 12 := .split 0 0x0 0 7 (70153573028455) box27658_12_gram41 box27658_12_gram54
private theorem box27658_12_gram40_checked : box27658_12_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram40_run box27658_12_gram40_left_eq box27658_12_gram40_right_eq box27658_12_gram41_checked box27658_12_gram54_checked

def box27658_12_gram39 : Tree 12 := .split 0 0x0 1 7 (-70861200318567) box27658_12_gram40 box27658_12_gram169
private theorem box27658_12_gram39_checked : box27658_12_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram39_run box27658_12_gram39_left_eq box27658_12_gram39_right_eq box27658_12_gram40_checked box27658_12_gram169_checked

def box27658_12_gram176 : Tree 12 := .split 0 0x0 1 7 (-79486479732840) box27658_12_gram177 box27658_12_gram184
private theorem box27658_12_gram176_checked : box27658_12_gram176.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram175_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram176_run box27658_12_gram176_left_eq box27658_12_gram176_right_eq box27658_12_gram177_checked box27658_12_gram184_checked

def box27658_12_gram175 : Tree 12 := .split 1 0x7653 0 7 (124465471359196) box27658_12_gram176 box27658_12_gram197
private theorem box27658_12_gram175_checked : box27658_12_gram175.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram173_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram175_run box27658_12_gram175_left_eq box27658_12_gram175_right_eq box27658_12_gram176_checked box27658_12_gram197_checked

def box27658_12_gram173 : Tree 12 := .split 2 0x43505071 1 7 (-88111759147113) box27658_12_gram174 box27658_12_gram175
private theorem box27658_12_gram173_checked : box27658_12_gram173.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram172_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram173_run box27658_12_gram173_left_eq box27658_12_gram173_right_eq box27658_12_gram174_checked box27658_12_gram175_checked

def box27658_12_gram172 : Tree 12 := .split 0 0x0 0 7 (135211958145941) box27658_12_gram173 box27658_12_gram206
private theorem box27658_12_gram172_checked : box27658_12_gram172.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram171_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram172_run box27658_12_gram172_left_eq box27658_12_gram172_right_eq box27658_12_gram173_checked box27658_12_gram206_checked

def box27658_12_gram171 : Tree 12 := .split 1 0x8071 0 7 (156704931719430) box27658_12_gram172 box27658_12_gram207
private theorem box27658_12_gram171_checked : box27658_12_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram170_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram171_run box27658_12_gram171_left_eq box27658_12_gram171_right_eq box27658_12_gram172_checked box27658_12_gram207_checked

def box27658_12_gram170 : Tree 12 := .split 0 0x0 1 7 (-70861200318567) box27658_12_gram171 box27658_12_gram208
private theorem box27658_12_gram170_checked : box27658_12_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram170_run box27658_12_gram170_left_eq box27658_12_gram170_right_eq box27658_12_gram171_checked box27658_12_gram208_checked

def box27658_12_gram38 : Tree 12 := .split 0 0x0 0 7 (113718984572452) box27658_12_gram39 box27658_12_gram170
private theorem box27658_12_gram38_checked : box27658_12_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram38_run box27658_12_gram38_left_eq box27658_12_gram38_right_eq box27658_12_gram39_checked box27658_12_gram170_checked

def box27658_12_gram0 : Tree 12 := .split 5 0x321021509784b1846152 1 7 (-115134239152676) box27658_12_gram1 box27658_12_gram38
private theorem box27658_12_gram0_checked : box27658_12_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_start = true :=
  Tree.checkToFrom_split_eq box27658_12_gram0_run box27658_12_gram0_left_eq box27658_12_gram0_right_eq box27658_12_gram1_checked box27658_12_gram38_checked

def box27658_12 : CoherenceTree 12 := .box box27658_12_gram0

theorem box27658_12_checked : box27658_12.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27658_12_gram0)
    box27658_12_start_eq box27658_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
