module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.box22706_11_gram78

/-! # Gram checks for row 22706 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_11_gram8 : Tree 12 := .split 2 0xa751a154 0 5 (190097087774079) box22706_11_gram9 box22706_11_gram14
private theorem box22706_11_gram8_checked : box22706_11_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram8_run box22706_11_gram8_left_eq box22706_11_gram8_right_eq box22706_11_gram9_checked box22706_11_gram14_checked

def box22706_11_gram27 : Tree 12 := .split 3 0xa341a1544351 0 5 (190097087774079) box22706_11_gram28 box22706_11_gram35
private theorem box22706_11_gram27_checked : box22706_11_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram27_run box22706_11_gram27_left_eq box22706_11_gram27_right_eq box22706_11_gram28_checked box22706_11_gram35_checked

def box22706_11_gram7 : Tree 12 := .split 0 0x0 4 5 (94287736538586) box22706_11_gram8 box22706_11_gram27
private theorem box22706_11_gram7_checked : box22706_11_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram7_run box22706_11_gram7_left_eq box22706_11_gram7_right_eq box22706_11_gram8_checked box22706_11_gram27_checked

def box22706_11_gram3 : Tree 12 := .split 1 0xa154 0 5 (171973061526451) box22706_11_gram4 box22706_11_gram7
private theorem box22706_11_gram3_checked : box22706_11_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram3_run box22706_11_gram3_left_eq box22706_11_gram3_right_eq box22706_11_gram4_checked box22706_11_gram7_checked

def box22706_11_gram1 : Tree 12 := .split 12 0x2130321075322130321021532130321021532130321095a4 4 5 (72733187333311) box22706_11_gram2 box22706_11_gram3
private theorem box22706_11_gram1_checked : box22706_11_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram1_run box22706_11_gram1_left_eq box22706_11_gram1_right_eq box22706_11_gram2_checked box22706_11_gram3_checked

def box22706_11_gram54 : Tree 12 := .split 3 0xa240a154a054 0 5 (190097087774079) box22706_11_gram55 box22706_11_gram58
private theorem box22706_11_gram54_checked : box22706_11_gram54.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram54_run box22706_11_gram54_left_eq box22706_11_gram54_right_eq box22706_11_gram55_checked box22706_11_gram58_checked

def box22706_11_gram53 : Tree 12 := .split 4 0x6490a05140515310 4 5 (135726191506515) box22706_11_gram54 box22706_11_gram69
private theorem box22706_11_gram53_checked : box22706_11_gram53.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram53_run box22706_11_gram53_left_eq box22706_11_gram53_right_eq box22706_11_gram54_checked box22706_11_gram69_checked

def box22706_11_gram49 : Tree 12 := .split 5 0x9541a3416490a1544051 0 5 (171973061526451) box22706_11_gram50 box22706_11_gram53
private theorem box22706_11_gram49_checked : box22706_11_gram49.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram49_run box22706_11_gram49_left_eq box22706_11_gram49_right_eq box22706_11_gram50_checked box22706_11_gram53_checked

def box22706_11_gram48 : Tree 12 := .split 18 0x548784302130321021534390213032104375215321303210215321303210215321303210 4 5 (155610097269169) box22706_11_gram49 box22706_11_gram78
private theorem box22706_11_gram48_checked : box22706_11_gram48.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram48_run box22706_11_gram48_left_eq box22706_11_gram48_right_eq box22706_11_gram49_checked box22706_11_gram78_checked

def box22706_11_gram0 : Tree 12 := .split 12 0x805150315021213032102153857153717351853121303210 4 5 (115842285743861) box22706_11_gram1 box22706_11_gram48
private theorem box22706_11_gram0_checked : box22706_11_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_start = true :=
  Tree.checkToFrom_split_eq box22706_11_gram0_run box22706_11_gram0_left_eq box22706_11_gram0_right_eq box22706_11_gram1_checked box22706_11_gram48_checked

def box22706_11 : CoherenceTree 12 := .box box22706_11_gram0

theorem box22706_11_checked : box22706_11.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22706_11_gram0)
    box22706_11_start_eq box22706_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
