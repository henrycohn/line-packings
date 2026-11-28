module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.box23860_24_gram136

/-! # Gram checks for row 23860 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_24_gram8 : Tree 12 := .split 12 0x324042536052703265403240431042534051432154b1b720 0 5 (177714832757619) box23860_24_gram9 box23860_24_gram14
private theorem box23860_24_gram8_checked : box23860_24_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram8_run box23860_24_gram8_left_eq box23860_24_gram8_right_eq box23860_24_gram9_checked box23860_24_gram14_checked

def box23860_24_gram19 : Tree 12 := .split 7 0x61b56052654161b061b554b1b051 0 5 (177714832757619) box23860_24_gram20 box23860_24_gram27
private theorem box23860_24_gram19_checked : box23860_24_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram19_run box23860_24_gram19_left_eq box23860_24_gram19_right_eq box23860_24_gram20_checked box23860_24_gram27_checked

def box23860_24_gram7 : Tree 12 := .split 11 0xb25121303210213032102130321073854251b0512150 1 11 (81678579633509) box23860_24_gram8 box23860_24_gram19
private theorem box23860_24_gram7_checked : box23860_24_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram7_run box23860_24_gram7_left_eq box23860_24_gram7_right_eq box23860_24_gram8_checked box23860_24_gram19_checked

def box23860_24_gram46 : Tree 12 := .split 1 0x54b1 0 5 (198175498902655) box23860_24_gram47 box23860_24_gram54
private theorem box23860_24_gram46_checked : box23860_24_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram34_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram46_run box23860_24_gram46_left_eq box23860_24_gram46_right_eq box23860_24_gram47_checked box23860_24_gram54_checked

def box23860_24_gram34 : Tree 12 := .split 0 0x0 1 11 (81678579633509) box23860_24_gram35 box23860_24_gram46
private theorem box23860_24_gram34_checked : box23860_24_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram34_run box23860_24_gram34_left_eq box23860_24_gram34_right_eq box23860_24_gram35_checked box23860_24_gram46_checked

def box23860_24_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (187945165830137) box23860_24_gram7 box23860_24_gram34
private theorem box23860_24_gram6_checked : box23860_24_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram6_run box23860_24_gram6_left_eq box23860_24_gram6_right_eq box23860_24_gram7_checked box23860_24_gram34_checked

def box23860_24_gram62 : Tree 12 := .split 11 0x21306510321061b02130321061b57385b05121505310 1 11 (103714746893129) box23860_24_gram63 box23860_24_gram74
private theorem box23860_24_gram62_checked : box23860_24_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram61_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram62_run box23860_24_gram62_left_eq box23860_24_gram62_right_eq box23860_24_gram63_checked box23860_24_gram74_checked

def box23860_24_gram80 : Tree 12 := .split 2 0x61b554b1 0 5 (198175498902655) box23860_24_gram81 box23860_24_gram88
private theorem box23860_24_gram80_checked : box23860_24_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram79_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram80_run box23860_24_gram80_left_eq box23860_24_gram80_right_eq box23860_24_gram81_checked box23860_24_gram88_checked

def box23860_24_gram79 : Tree 12 := .split 0 0x0 1 11 (103714746893129) box23860_24_gram80 box23860_24_gram95
private theorem box23860_24_gram79_checked : box23860_24_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram61_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram79_run box23860_24_gram79_left_eq box23860_24_gram79_right_eq box23860_24_gram80_checked box23860_24_gram95_checked

def box23860_24_gram61 : Tree 12 := .split 1 0x4381 0 5 (187945165830137) box23860_24_gram62 box23860_24_gram79
private theorem box23860_24_gram61_checked : box23860_24_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram61_run box23860_24_gram61_left_eq box23860_24_gram61_right_eq box23860_24_gram62_checked box23860_24_gram79_checked

def box23860_24_gram5 : Tree 12 := .split 0 0x0 1 11 (92696663263319) box23860_24_gram6 box23860_24_gram61
private theorem box23860_24_gram5_checked : box23860_24_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram5_run box23860_24_gram5_left_eq box23860_24_gram5_right_eq box23860_24_gram6_checked box23860_24_gram61_checked

def box23860_24_gram3 : Tree 12 := .split 0 0x0 0 5 (167484499685101) box23860_24_gram4 box23860_24_gram5
private theorem box23860_24_gram3_checked : box23860_24_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram3_run box23860_24_gram3_left_eq box23860_24_gram3_right_eq box23860_24_gram4_checked box23860_24_gram5_checked

def box23860_24_gram1 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (70660496003699) box23860_24_gram2 box23860_24_gram3
private theorem box23860_24_gram1_checked : box23860_24_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram1_run box23860_24_gram1_left_eq box23860_24_gram1_right_eq box23860_24_gram2_checked box23860_24_gram3_checked

def box23860_24_gram112 : Tree 12 := .split 3 0x61b5654054b1 0 5 (187945165830137) box23860_24_gram113 box23860_24_gram118
private theorem box23860_24_gram112_checked : box23860_24_gram112.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram111_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram112_run box23860_24_gram112_left_eq box23860_24_gram112_right_eq box23860_24_gram113_checked box23860_24_gram118_checked

def box23860_24_gram111 : Tree 12 := .split 0 0x0 1 11 (136768997782560) box23860_24_gram112 box23860_24_gram129
private theorem box23860_24_gram111_checked : box23860_24_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram109_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram111_run box23860_24_gram111_left_eq box23860_24_gram111_right_eq box23860_24_gram112_checked box23860_24_gram129_checked

def box23860_24_gram109 : Tree 12 := .split 0 0x0 0 5 (167484499685101) box23860_24_gram110 box23860_24_gram111
private theorem box23860_24_gram109_checked : box23860_24_gram109.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram108_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram109_run box23860_24_gram109_left_eq box23860_24_gram109_right_eq box23860_24_gram110_checked box23860_24_gram111_checked

def box23860_24_gram108 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (158805165042181) box23860_24_gram109 box23860_24_gram136
private theorem box23860_24_gram108_checked : box23860_24_gram108.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram108_run box23860_24_gram108_left_eq box23860_24_gram108_right_eq box23860_24_gram109_checked box23860_24_gram136_checked

def box23860_24_gram0 : Tree 12 := .split 2 0x21532130 1 11 (114732830522940) box23860_24_gram1 box23860_24_gram108
private theorem box23860_24_gram0_checked : box23860_24_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_start = true :=
  Tree.checkToFrom_split_eq box23860_24_gram0_run box23860_24_gram0_left_eq box23860_24_gram0_right_eq box23860_24_gram1_checked box23860_24_gram108_checked

def box23860_24 : CoherenceTree 12 := .box box23860_24_gram0

theorem box23860_24_checked : box23860_24.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (208221114021707, 208405831975173) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208405831975173)) (t := box23860_24_gram0)
    box23860_24_start_eq box23860_24_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
