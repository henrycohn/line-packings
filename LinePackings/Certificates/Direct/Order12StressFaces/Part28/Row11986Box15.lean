module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.box11986_15_gram88

/-! # Gram checks for row 11986 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_15_gram50 : Tree 12 := .split 0 0x0 0 10 (121504999912933) box11986_15_gram51 box11986_15_gram64
private theorem box11986_15_gram50_checked : box11986_15_gram50.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box11986_15_gram50_run box11986_15_gram50_left_eq box11986_15_gram50_right_eq box11986_15_gram51_checked box11986_15_gram64_checked

def box11986_15_gram49 : Tree 12 := .split 0 0x0 0 5 (132812140036813) box11986_15_gram50 box11986_15_gram75
private theorem box11986_15_gram49_checked : box11986_15_gram49.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box11986_15_gram49_run box11986_15_gram49_left_eq box11986_15_gram49_right_eq box11986_15_gram50_checked box11986_15_gram75_checked

def box11986_15_gram37 : Tree 12 := .split 0 0x0 0 10 (103866228365632) box11986_15_gram38 box11986_15_gram49
private theorem box11986_15_gram37_checked : box11986_15_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box11986_15_gram37_run box11986_15_gram37_left_eq box11986_15_gram37_right_eq box11986_15_gram38_checked box11986_15_gram49_checked

def box11986_15_gram76 : Tree 12 := .split 0 0x0 0 10 (174421314554836) box11986_15_gram77 box11986_15_gram88
private theorem box11986_15_gram76_checked : box11986_15_gram76.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box11986_15_gram76_run box11986_15_gram76_left_eq box11986_15_gram76_right_eq box11986_15_gram77_checked box11986_15_gram88_checked

def box11986_15_gram36 : Tree 12 := .split 2 0x81707053 0 10 (139143771460234) box11986_15_gram37 box11986_15_gram76
private theorem box11986_15_gram36_checked : box11986_15_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_15_gram36_run box11986_15_gram36_left_eq box11986_15_gram36_right_eq box11986_15_gram37_checked box11986_15_gram76_checked

def box11986_15_gram16 : Tree 12 := .split 0 0x0 0 5 (102442533839450) box11986_15_gram17 box11986_15_gram36
private theorem box11986_15_gram16_checked : box11986_15_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_15_gram16_run box11986_15_gram16_left_eq box11986_15_gram16_right_eq box11986_15_gram17_checked box11986_15_gram36_checked

def box11986_15_gram0 : Tree 12 := .split 8 0xa385a08551737053b072403132702130 0 10 (68588685271030) box11986_15_gram1 box11986_15_gram16
private theorem box11986_15_gram0_checked : box11986_15_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_start = true :=
  Tree.checkToFrom_split_eq box11986_15_gram0_run box11986_15_gram0_left_eq box11986_15_gram0_right_eq box11986_15_gram1_checked box11986_15_gram16_checked

def box11986_15 : CoherenceTree 12 := .box box11986_15_gram0

theorem box11986_15_checked : box11986_15.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11986_15_gram0)
    box11986_15_start_eq box11986_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
