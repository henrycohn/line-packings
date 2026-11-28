module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.box23068_11_gram122

/-! # Gram checks for row 23068 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_11_gram4 : Tree 12 := .split 4 0x54b1b941b460b051 0 5 (186737609256080) box23068_11_gram5 box23068_11_gram16
private theorem box23068_11_gram4_checked : box23068_11_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram4_run box23068_11_gram4_left_eq box23068_11_gram4_right_eq box23068_11_gram5_checked box23068_11_gram16_checked

def box23068_11_gram26 : Tree 12 := .split 3 0x805132505310 1 11 (68843088220026) box23068_11_gram27 box23068_11_gram36
private theorem box23068_11_gram26_checked : box23068_11_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram26_run box23068_11_gram26_left_eq box23068_11_gram26_right_eq box23068_11_gram27_checked box23068_11_gram36_checked

def box23068_11_gram47 : Tree 12 := .split 2 0x61b57150 1 11 (68843088220026) box23068_11_gram48 box23068_11_gram59
private theorem box23068_11_gram47_checked : box23068_11_gram47.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram47_run box23068_11_gram47_left_eq box23068_11_gram47_right_eq box23068_11_gram48_checked box23068_11_gram59_checked

def box23068_11_gram25 : Tree 12 := .split 1 0x85b1 0 5 (186737609256080) box23068_11_gram26 box23068_11_gram47
private theorem box23068_11_gram25_checked : box23068_11_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram25_run box23068_11_gram25_left_eq box23068_11_gram25_right_eq box23068_11_gram26_checked box23068_11_gram47_checked

def box23068_11_gram3 : Tree 12 := .split 0 0x0 1 11 (54394048948383) box23068_11_gram4 box23068_11_gram25
private theorem box23068_11_gram3_checked : box23068_11_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram3_run box23068_11_gram3_left_eq box23068_11_gram3_right_eq box23068_11_gram4_checked box23068_11_gram25_checked

def box23068_11_gram1 : Tree 12 := .split 19 0x5021213071203210215370322130321021532130321021532130321021533210215321303210 0 5 (165254104490454) box23068_11_gram2 box23068_11_gram3
private theorem box23068_11_gram1_checked : box23068_11_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram1_run box23068_11_gram1_left_eq box23068_11_gram1_right_eq box23068_11_gram2_checked box23068_11_gram3_checked

def box23068_11_gram78 : Tree 12 := .split 14 0xb75260522130651032106052651061b5605265b061b0b251b0512150 1 11 (97101822533589) box23068_11_gram79 box23068_11_gram90
private theorem box23068_11_gram78_checked : box23068_11_gram78.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram78_run box23068_11_gram78_left_eq box23068_11_gram78_right_eq box23068_11_gram79_checked box23068_11_gram90_checked

def box23068_11_gram97 : Tree 12 := .split 6 0x713232102153715021505310 1 11 (97101822533589) box23068_11_gram98 box23068_11_gram113
private theorem box23068_11_gram97_checked : box23068_11_gram97.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram97_run box23068_11_gram97_left_eq box23068_11_gram97_right_eq box23068_11_gram98_checked box23068_11_gram113_checked

def box23068_11_gram77 : Tree 12 := .split 0 0x0 0 5 (186737609256080) box23068_11_gram78 box23068_11_gram97
private theorem box23068_11_gram77_checked : box23068_11_gram77.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram77_run box23068_11_gram77_left_eq box23068_11_gram77_right_eq box23068_11_gram78_checked box23068_11_gram97_checked

def box23068_11_gram76 : Tree 12 := .split 0 0x0 1 11 (110911517575509) box23068_11_gram77 box23068_11_gram122
private theorem box23068_11_gram76_checked : box23068_11_gram76.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram76_run box23068_11_gram76_left_eq box23068_11_gram76_right_eq box23068_11_gram77_checked box23068_11_gram122_checked

def box23068_11_gram74 : Tree 12 := .split 19 0x5021213071203210215321303210215370322130321021532130321021533210215321303210 0 5 (165254104490454) box23068_11_gram75 box23068_11_gram76
private theorem box23068_11_gram74_checked : box23068_11_gram74.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram74_run box23068_11_gram74_left_eq box23068_11_gram74_right_eq box23068_11_gram75_checked box23068_11_gram76_checked

def box23068_11_gram0 : Tree 12 := .split 3 0x8273b4814390 1 11 (83292127491669) box23068_11_gram1 box23068_11_gram74
private theorem box23068_11_gram0_checked : box23068_11_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_start = true :=
  Tree.checkToFrom_split_eq box23068_11_gram0_run box23068_11_gram0_left_eq box23068_11_gram0_right_eq box23068_11_gram1_checked box23068_11_gram74_checked

def box23068_11 : CoherenceTree 12 := .box box23068_11_gram0

theorem box23068_11_checked : box23068_11.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23068_11_gram0)
    box23068_11_start_eq box23068_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
