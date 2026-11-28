module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.box23068_13_gram152

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_13_gram5 : Tree 12 := .split 18 0x70324390321076324051213032106352615254b16570b460914021303210405121505310 1 11 (41774318537046) box23068_13_gram6 box23068_13_gram9
private theorem box23068_13_gram5_checked : box23068_13_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram5_run box23068_13_gram5_left_eq box23068_13_gram5_right_eq box23068_13_gram6_checked box23068_13_gram9_checked

def box23068_13_gram4 : Tree 12 := .split 3 0x54b1b460b051 0 5 (187478418309003) box23068_13_gram5 box23068_13_gram18
private theorem box23068_13_gram4_checked : box23068_13_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram4_run box23068_13_gram4_left_eq box23068_13_gram4_right_eq box23068_13_gram5_checked box23068_13_gram18_checked

def box23068_13_gram31 : Tree 12 := .split 1 0x61b5 0 5 (176737634545718) box23068_13_gram32 box23068_13_gram37
private theorem box23068_13_gram31_checked : box23068_13_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram31_run box23068_13_gram31_left_eq box23068_13_gram31_right_eq box23068_13_gram32_checked box23068_13_gram37_checked

def box23068_13_gram44 : Tree 12 := .split 8 0xb7627632635265b0b310b210b251b051 0 5 (176737634545718) box23068_13_gram45 box23068_13_gram52
private theorem box23068_13_gram44_checked : box23068_13_gram44.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram44_run box23068_13_gram44_left_eq box23068_13_gram44_right_eq box23068_13_gram45_checked box23068_13_gram52_checked

def box23068_13_gram30 : Tree 12 := .split 1 0x8051 1 11 (69958371406483) box23068_13_gram31 box23068_13_gram44
private theorem box23068_13_gram30_checked : box23068_13_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram30_run box23068_13_gram30_left_eq box23068_13_gram30_right_eq box23068_13_gram31_checked box23068_13_gram44_checked

def box23068_13_gram62 : Tree 12 := .split 2 0xb310b051 0 5 (198219202072288) box23068_13_gram63 box23068_13_gram70
private theorem box23068_13_gram62_checked : box23068_13_gram62.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram62_run box23068_13_gram62_left_eq box23068_13_gram62_right_eq box23068_13_gram63_checked box23068_13_gram70_checked

def box23068_13_gram77 : Tree 12 := .split 2 0x805185b1 0 5 (198219202072288) box23068_13_gram78 box23068_13_gram85
private theorem box23068_13_gram77_checked : box23068_13_gram77.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram77_run box23068_13_gram77_left_eq box23068_13_gram77_right_eq box23068_13_gram78_checked box23068_13_gram85_checked

def box23068_13_gram61 : Tree 12 := .split 2 0x61b57150 1 11 (69958371406483) box23068_13_gram62 box23068_13_gram77
private theorem box23068_13_gram61_checked : box23068_13_gram61.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram61_run box23068_13_gram61_left_eq box23068_13_gram61_right_eq box23068_13_gram62_checked box23068_13_gram77_checked

def box23068_13_gram29 : Tree 12 := .split 1 0x85b1 0 5 (187478418309003) box23068_13_gram30 box23068_13_gram61
private theorem box23068_13_gram29_checked : box23068_13_gram29.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram29_run box23068_13_gram29_left_eq box23068_13_gram29_right_eq box23068_13_gram30_checked box23068_13_gram61_checked

def box23068_13_gram3 : Tree 12 := .split 0 0x0 1 11 (55866344971765) box23068_13_gram4 box23068_13_gram29
private theorem box23068_13_gram3_checked : box23068_13_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram3_run box23068_13_gram3_left_eq box23068_13_gram3_right_eq box23068_13_gram4_checked box23068_13_gram29_checked

def box23068_13_gram1 : Tree 12 := .split 20 0x50212130712032102153703221303210215321303210215321303210215321303210215321303210 0 5 (165996850782434) box23068_13_gram2 box23068_13_gram3
private theorem box23068_13_gram1_checked : box23068_13_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram1_run box23068_13_gram1_left_eq box23068_13_gram1_right_eq box23068_13_gram2_checked box23068_13_gram3_checked

def box23068_13_gram96 : Tree 12 := .split 9 0x605265106052651061b5605265b061b0b051 1 11 (97551918692786) box23068_13_gram97 box23068_13_gram110
private theorem box23068_13_gram96_checked : box23068_13_gram96.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram96_run box23068_13_gram96_left_eq box23068_13_gram96_right_eq box23068_13_gram97_checked box23068_13_gram110_checked

def box23068_13_gram121 : Tree 12 := .split 1 0x7150 1 11 (97551918692786) box23068_13_gram122 box23068_13_gram137
private theorem box23068_13_gram121_checked : box23068_13_gram121.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram121_run box23068_13_gram121_left_eq box23068_13_gram121_right_eq box23068_13_gram122_checked box23068_13_gram137_checked

def box23068_13_gram95 : Tree 12 := .split 0 0x0 0 5 (187478418309003) box23068_13_gram96 box23068_13_gram121
private theorem box23068_13_gram95_checked : box23068_13_gram95.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram95_run box23068_13_gram95_left_eq box23068_13_gram95_right_eq box23068_13_gram96_checked box23068_13_gram121_checked

def box23068_13_gram94 : Tree 12 := .split 0 0x0 1 11 (111053439544371) box23068_13_gram95 box23068_13_gram152
private theorem box23068_13_gram94_checked : box23068_13_gram94.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram94_run box23068_13_gram94_left_eq box23068_13_gram94_right_eq box23068_13_gram95_checked box23068_13_gram152_checked

def box23068_13_gram92 : Tree 12 := .split 20 0x50212130712032102153213032102153703221303210215321303210215321303210215321303210 0 5 (165996850782434) box23068_13_gram93 box23068_13_gram94
private theorem box23068_13_gram92_checked : box23068_13_gram92.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram92_run box23068_13_gram92_left_eq box23068_13_gram92_right_eq box23068_13_gram93_checked box23068_13_gram94_checked

def box23068_13_gram0 : Tree 12 := .split 5 0xa2738273a581b4814390 1 11 (84050397841202) box23068_13_gram1 box23068_13_gram92
private theorem box23068_13_gram0_checked : box23068_13_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_start = true :=
  Tree.checkToFrom_split_eq box23068_13_gram0_run box23068_13_gram0_left_eq box23068_13_gram0_right_eq box23068_13_gram1_checked box23068_13_gram92_checked

def box23068_13 : CoherenceTree 12 := .box box23068_13_gram0

theorem box23068_13_checked : box23068_13.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23068_13_gram0)
    box23068_13_start_eq box23068_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
