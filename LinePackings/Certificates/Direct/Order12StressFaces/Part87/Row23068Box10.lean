module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10.box23068_10_gram90

/-! # Gram checks for row 23068 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_10_gram4 : Tree 12 := .split 6 0x54b1b941b46071204210b051 0 5 (186364358712029) box23068_10_gram5 box23068_10_gram16
private theorem box23068_10_gram4_checked : box23068_10_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_10_gram4_run box23068_10_gram4_left_eq box23068_10_gram4_right_eq box23068_10_gram5_checked box23068_10_gram16_checked

def box23068_10_gram22 : Tree 12 := .split 1 0x8051 1 11 (68267357823907) box23068_10_gram23 box23068_10_gram32
private theorem box23068_10_gram22_checked : box23068_10_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box23068_10_gram22_run box23068_10_gram22_left_eq box23068_10_gram22_right_eq box23068_10_gram23_checked box23068_10_gram32_checked

def box23068_10_gram41 : Tree 12 := .split 0 0x0 1 11 (68267357823907) box23068_10_gram42 box23068_10_gram47
private theorem box23068_10_gram41_checked : box23068_10_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram41_run box23068_10_gram41_left_eq box23068_10_gram41_right_eq box23068_10_gram42_checked box23068_10_gram47_checked

def box23068_10_gram21 : Tree 12 := .split 4 0x8051712061b585b1 0 5 (186364358712029) box23068_10_gram22 box23068_10_gram41
private theorem box23068_10_gram21_checked : box23068_10_gram21.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram21_run box23068_10_gram21_left_eq box23068_10_gram21_right_eq box23068_10_gram22_checked box23068_10_gram41_checked

def box23068_10_gram3 : Tree 12 := .split 1 0x7032 1 11 (53646811504021) box23068_10_gram4 box23068_10_gram21
private theorem box23068_10_gram3_checked : box23068_10_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram3_run box23068_10_gram3_left_eq box23068_10_gram3_right_eq box23068_10_gram4_checked box23068_10_gram21_checked

def box23068_10_gram1 : Tree 12 := .split 17 0x50212130321021532130321021532130321021532130321021533210215321303210 0 5 (164877039309284) box23068_10_gram2 box23068_10_gram3
private theorem box23068_10_gram1_checked : box23068_10_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_10_gram1_run box23068_10_gram1_left_eq box23068_10_gram1_right_eq box23068_10_gram2_checked box23068_10_gram3_checked

def box23068_10_gram73 : Tree 12 := .split 3 0x715371505310 1 11 (96853829036344) box23068_10_gram74 box23068_10_gram85
private theorem box23068_10_gram73_checked : box23068_10_gram73.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram73_run box23068_10_gram73_left_eq box23068_10_gram73_right_eq box23068_10_gram74_checked box23068_10_gram85_checked

def box23068_10_gram61 : Tree 12 := .split 1 0x7120 0 5 (186364358712029) box23068_10_gram62 box23068_10_gram73
private theorem box23068_10_gram61_checked : box23068_10_gram61.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box23068_10_gram61_run box23068_10_gram61_left_eq box23068_10_gram61_right_eq box23068_10_gram62_checked box23068_10_gram73_checked

def box23068_10_gram60 : Tree 12 := .split 1 0x7032 1 11 (110819753928896) box23068_10_gram61 box23068_10_gram90
private theorem box23068_10_gram60_checked : box23068_10_gram60.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram60_run box23068_10_gram60_left_eq box23068_10_gram60_right_eq box23068_10_gram61_checked box23068_10_gram90_checked

def box23068_10_gram58 : Tree 12 := .split 17 0x50212130321021532130321021532130321021532130321021533210215321303210 0 5 (164877039309284) box23068_10_gram59 box23068_10_gram60
private theorem box23068_10_gram58_checked : box23068_10_gram58.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_10_gram58_run box23068_10_gram58_left_eq box23068_10_gram58_right_eq box23068_10_gram59_checked box23068_10_gram60_checked

def box23068_10_gram0 : Tree 12 := .split 4 0x8273a581b4814390 1 11 (82887904143793) box23068_10_gram1 box23068_10_gram58
private theorem box23068_10_gram0_checked : box23068_10_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_10_start = true :=
  Tree.checkToFrom_split_eq box23068_10_gram0_run box23068_10_gram0_left_eq box23068_10_gram0_right_eq box23068_10_gram1_checked box23068_10_gram58_checked

def box23068_10 : CoherenceTree 12 := .box box23068_10_gram0

theorem box23068_10_checked : box23068_10.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23068_10_gram0)
    box23068_10_start_eq box23068_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
