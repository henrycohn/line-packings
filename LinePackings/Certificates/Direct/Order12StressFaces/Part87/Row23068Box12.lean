module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.box23068_12_gram134

/-! # Gram checks for row 23068 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_12_gram5 : Tree 12 := .split 25 0x709471327032746076402130321061524051213032107632703254b14390b460746021303210635240516570715021505310 1 11 (40861095574963) box23068_12_gram6 box23068_12_gram9
private theorem box23068_12_gram5_checked : box23068_12_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram5_run box23068_12_gram5_left_eq box23068_12_gram5_right_eq box23068_12_gram6_checked box23068_12_gram9_checked

def box23068_12_gram4 : Tree 12 := .split 4 0x54b1b941b460b051 0 5 (187108982374565) box23068_12_gram5 box23068_12_gram16
private theorem box23068_12_gram4_checked : box23068_12_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram4_run box23068_12_gram4_left_eq box23068_12_gram4_right_eq box23068_12_gram5_checked box23068_12_gram16_checked

def box23068_12_gram26 : Tree 12 := .split 1 0x8051 1 11 (69406963755973) box23068_12_gram27 box23068_12_gram38
private theorem box23068_12_gram26_checked : box23068_12_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram26_run box23068_12_gram26_left_eq box23068_12_gram26_right_eq box23068_12_gram27_checked box23068_12_gram38_checked

def box23068_12_gram49 : Tree 12 := .split 2 0x61b57150 1 11 (69406963755973) box23068_12_gram50 box23068_12_gram63
private theorem box23068_12_gram49_checked : box23068_12_gram49.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram49_run box23068_12_gram49_left_eq box23068_12_gram49_right_eq box23068_12_gram50_checked box23068_12_gram63_checked

def box23068_12_gram25 : Tree 12 := .split 1 0x85b1 0 5 (187108982374565) box23068_12_gram26 box23068_12_gram49
private theorem box23068_12_gram25_checked : box23068_12_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram25_run box23068_12_gram25_left_eq box23068_12_gram25_right_eq box23068_12_gram26_checked box23068_12_gram49_checked

def box23068_12_gram3 : Tree 12 := .split 0 0x0 1 11 (55134029665468) box23068_12_gram4 box23068_12_gram25
private theorem box23068_12_gram3_checked : box23068_12_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram3_run box23068_12_gram3_left_eq box23068_12_gram3_right_eq box23068_12_gram4_checked box23068_12_gram25_checked

def box23068_12_gram1 : Tree 12 := .split 17 0x50212130712032102153703221303210215321303210215321303210215321303210 0 5 (165627414820491) box23068_12_gram2 box23068_12_gram3
private theorem box23068_12_gram1_checked : box23068_12_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram1_run box23068_12_gram1_left_eq box23068_12_gram1_right_eq box23068_12_gram2_checked box23068_12_gram3_checked

def box23068_12_gram82 : Tree 12 := .split 14 0x6052213065103210605221306510321061b5605265b061b0b0512150 1 11 (97334735185233) box23068_12_gram83 box23068_12_gram94
private theorem box23068_12_gram82_checked : box23068_12_gram82.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram82_run box23068_12_gram82_left_eq box23068_12_gram82_right_eq box23068_12_gram83_checked box23068_12_gram94_checked

def box23068_12_gram103 : Tree 12 := .split 6 0x713232102153715021505310 1 11 (97334735185233) box23068_12_gram104 box23068_12_gram119
private theorem box23068_12_gram103_checked : box23068_12_gram103.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram103_run box23068_12_gram103_left_eq box23068_12_gram103_right_eq box23068_12_gram104_checked box23068_12_gram119_checked

def box23068_12_gram81 : Tree 12 := .split 0 0x0 0 5 (187108982374565) box23068_12_gram82 box23068_12_gram103
private theorem box23068_12_gram81_checked : box23068_12_gram81.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram81_run box23068_12_gram81_left_eq box23068_12_gram81_right_eq box23068_12_gram82_checked box23068_12_gram103_checked

def box23068_12_gram80 : Tree 12 := .split 0 0x0 1 11 (110989572523989) box23068_12_gram81 box23068_12_gram134
private theorem box23068_12_gram80_checked : box23068_12_gram80.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram80_run box23068_12_gram80_left_eq box23068_12_gram80_right_eq box23068_12_gram81_checked box23068_12_gram134_checked

def box23068_12_gram78 : Tree 12 := .split 17 0x50212130712032102153213032102153703221303210215321303210215321303210 0 5 (165627414820491) box23068_12_gram79 box23068_12_gram80
private theorem box23068_12_gram78_checked : box23068_12_gram78.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram78_run box23068_12_gram78_left_eq box23068_12_gram78_right_eq box23068_12_gram79_checked box23068_12_gram80_checked

def box23068_12_gram0 : Tree 12 := .split 3 0x8273b4814390 1 11 (83679897846478) box23068_12_gram1 box23068_12_gram78
private theorem box23068_12_gram0_checked : box23068_12_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_start = true :=
  Tree.checkToFrom_split_eq box23068_12_gram0_run box23068_12_gram0_left_eq box23068_12_gram0_right_eq box23068_12_gram1_checked box23068_12_gram78_checked

def box23068_12 : CoherenceTree 12 := .box box23068_12_gram0

theorem box23068_12_checked : box23068_12.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23068_12_gram0)
    box23068_12_start_eq box23068_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
