module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram225
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram247
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.box18909_6_gram266

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_6_gram36 : Tree 12 := .split 1 0x9051 3 9 (-59230888609948) box18909_6_gram37 box18909_6_gram68
private theorem box18909_6_gram36_checked : box18909_6_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram36_run box18909_6_gram36_left_eq box18909_6_gram36_right_eq box18909_6_gram37_checked box18909_6_gram68_checked

def box18909_6_gram35 : Tree 12 := .split 0 0x0 1 9 (81764391993798) box18909_6_gram36 box18909_6_gram87
private theorem box18909_6_gram35_checked : box18909_6_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram35_run box18909_6_gram35_left_eq box18909_6_gram35_right_eq box18909_6_gram36_checked box18909_6_gram87_checked

def box18909_6_gram17 : Tree 12 := .split 0 0x0 5 9 (-4475157583004) box18909_6_gram18 box18909_6_gram35
private theorem box18909_6_gram17_checked : box18909_6_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram17_run box18909_6_gram17_left_eq box18909_6_gram17_right_eq box18909_6_gram18_checked box18909_6_gram35_checked

def box18909_6_gram1 : Tree 12 := .split 19 0x2130321021536052502182302130321021532130321072532153213032102153935121303210 3 9 (-98397669133917) box18909_6_gram2 box18909_6_gram17
private theorem box18909_6_gram1_checked : box18909_6_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram1_run box18909_6_gram1_left_eq box18909_6_gram1_right_eq box18909_6_gram2_checked box18909_6_gram17_checked

def box18909_6_gram131 : Tree 12 := .split 1 0x6397 5 9 (93349245035687) box18909_6_gram132 box18909_6_gram149
private theorem box18909_6_gram131_checked : box18909_6_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram130_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram131_run box18909_6_gram131_left_eq box18909_6_gram131_right_eq box18909_6_gram132_checked box18909_6_gram149_checked

def box18909_6_gram130 : Tree 12 := .split 0 0x0 3 9 (-66641564686245) box18909_6_gram131 box18909_6_gram160
private theorem box18909_6_gram130_checked : box18909_6_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram129_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram130_run box18909_6_gram130_left_eq box18909_6_gram130_right_eq box18909_6_gram131_checked box18909_6_gram160_checked

def box18909_6_gram169 : Tree 12 := .split 6 0x91747491917474919174a971 3 9 (-66641564686245) box18909_6_gram170 box18909_6_gram187
private theorem box18909_6_gram169_checked : box18909_6_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram169_run box18909_6_gram169_left_eq box18909_6_gram169_right_eq box18909_6_gram170_checked box18909_6_gram187_checked

def box18909_6_gram129 : Tree 12 := .split 0 0x0 1 9 (81764391993798) box18909_6_gram130 box18909_6_gram169
private theorem box18909_6_gram129_checked : box18909_6_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram128_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram129_run box18909_6_gram129_left_eq box18909_6_gram129_right_eq box18909_6_gram130_checked box18909_6_gram169_checked

def box18909_6_gram246 : Tree 12 := .split 0 0x0 5 9 (162541408874020) box18909_6_gram247 box18909_6_gram266
private theorem box18909_6_gram246_checked : box18909_6_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram232_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram246_run box18909_6_gram246_left_eq box18909_6_gram246_right_eq box18909_6_gram247_checked box18909_6_gram266_checked

def box18909_6_gram232 : Tree 12 := .split 3 0x917474919174 3 9 (-66641564686245) box18909_6_gram233 box18909_6_gram246
private theorem box18909_6_gram232_checked : box18909_6_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram224_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram232_run box18909_6_gram232_left_eq box18909_6_gram232_right_eq box18909_6_gram233_checked box18909_6_gram246_checked

def box18909_6_gram224 : Tree 12 := .split 0 0x0 1 9 (81764391993798) box18909_6_gram225 box18909_6_gram232
private theorem box18909_6_gram224_checked : box18909_6_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram128_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram224_run box18909_6_gram224_left_eq box18909_6_gram224_right_eq box18909_6_gram225_checked box18909_6_gram232_checked

def box18909_6_gram128 : Tree 12 := .split 0 0x0 5 9 (129318677414613) box18909_6_gram129 box18909_6_gram224
private theorem box18909_6_gram128_checked : box18909_6_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram96_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram128_run box18909_6_gram128_left_eq box18909_6_gram128_right_eq box18909_6_gram129_checked box18909_6_gram224_checked

def box18909_6_gram96 : Tree 12 := .split 17 0x42103210215360525021823021303210215321303210215321303210215321303210 3 9 (-113219021286511) box18909_6_gram97 box18909_6_gram128
private theorem box18909_6_gram96_checked : box18909_6_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram96_run box18909_6_gram96_left_eq box18909_6_gram96_right_eq box18909_6_gram97_checked box18909_6_gram128_checked

def box18909_6_gram0 : Tree 12 := .split 20 0x21532130321021532130321021532130321021532130321021532130321021539531438081402130 5 9 (57379812656762) box18909_6_gram1 box18909_6_gram96
private theorem box18909_6_gram0_checked : box18909_6_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_start = true :=
  Tree.checkToFrom_split_eq box18909_6_gram0_run box18909_6_gram0_left_eq box18909_6_gram0_right_eq box18909_6_gram1_checked box18909_6_gram96_checked

def box18909_6 : CoherenceTree 12 := .box box18909_6_gram0

theorem box18909_6_checked : box18909_6.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18909_6_gram0)
    box18909_6_start_eq box18909_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
