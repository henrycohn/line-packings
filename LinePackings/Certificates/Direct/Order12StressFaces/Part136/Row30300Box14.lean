module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.box30300_14_gram156

/-! # Gram checks for row 30300 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_14_gram5 : Tree 12 := .split 1 0x5362 4 5 (91653375790856) box30300_14_gram6 box30300_14_gram19
private theorem box30300_14_gram5_checked : box30300_14_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram5_run box30300_14_gram5_left_eq box30300_14_gram5_right_eq box30300_14_gram6_checked box30300_14_gram19_checked

def box30300_14_gram53 : Tree 12 := .split 0 0x0 4 5 (81174206868831) box30300_14_gram54 box30300_14_gram63
private theorem box30300_14_gram53_checked : box30300_14_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram53_run box30300_14_gram53_left_eq box30300_14_gram53_right_eq box30300_14_gram54_checked box30300_14_gram63_checked

def box30300_14_gram37 : Tree 12 := .split 1 0x9154 5 6 (87466478403719) box30300_14_gram38 box30300_14_gram53
private theorem box30300_14_gram37_checked : box30300_14_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram37_run box30300_14_gram37_left_eq box30300_14_gram37_right_eq box30300_14_gram38_checked box30300_14_gram53_checked

def box30300_14_gram77 : Tree 12 := .split 1 0x5362 4 5 (102132544712880) box30300_14_gram78 box30300_14_gram87
private theorem box30300_14_gram77_checked : box30300_14_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram77_run box30300_14_gram77_left_eq box30300_14_gram77_right_eq box30300_14_gram78_checked box30300_14_gram87_checked

def box30300_14_gram76 : Tree 12 := .split 0 0x0 5 6 (87466478403719) box30300_14_gram77 box30300_14_gram96
private theorem box30300_14_gram76_checked : box30300_14_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram76_run box30300_14_gram76_left_eq box30300_14_gram76_right_eq box30300_14_gram77_checked box30300_14_gram96_checked

def box30300_14_gram36 : Tree 12 := .split 0 0x0 4 5 (91653375790856) box30300_14_gram37 box30300_14_gram76
private theorem box30300_14_gram36_checked : box30300_14_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram36_run box30300_14_gram36_left_eq box30300_14_gram36_right_eq box30300_14_gram37_checked box30300_14_gram76_checked

def box30300_14_gram4 : Tree 12 := .split 3 0xb194b4659154 5 6 (67903773022049) box30300_14_gram5 box30300_14_gram36
private theorem box30300_14_gram4_checked : box30300_14_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram4_run box30300_14_gram4_left_eq box30300_14_gram4_right_eq box30300_14_gram5_checked box30300_14_gram36_checked

def box30300_14_gram2 : Tree 12 := .split 0 0x0 4 5 (70695037946807) box30300_14_gram3 box30300_14_gram4
private theorem box30300_14_gram2_checked : box30300_14_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram2_run box30300_14_gram2_left_eq box30300_14_gram2_right_eq box30300_14_gram3_checked box30300_14_gram4_checked

def box30300_14_gram1 : Tree 12 := .split 0 0x0 5 6 (107029183785389) box30300_14_gram2 box30300_14_gram109
private theorem box30300_14_gram1_checked : box30300_14_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram1_run box30300_14_gram1_left_eq box30300_14_gram1_right_eq box30300_14_gram2_checked box30300_14_gram109_checked

def box30300_14_gram130 : Tree 12 := .split 5 0x31655310548631655362 4 5 (133652704457810) box30300_14_gram131 box30300_14_gram140
private theorem box30300_14_gram130_checked : box30300_14_gram130.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram130_run box30300_14_gram130_left_eq box30300_14_gram130_right_eq box30300_14_gram131_checked box30300_14_gram140_checked

def box30300_14_gram143 : Tree 12 := .split 2 0x5486a654 4 5 (126920247976209) box30300_14_gram144 box30300_14_gram155
private theorem box30300_14_gram143_checked : box30300_14_gram143.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram129_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram143_run box30300_14_gram143_left_eq box30300_14_gram143_right_eq box30300_14_gram144_checked box30300_14_gram155_checked

def box30300_14_gram129 : Tree 12 := .split 0 0x0 5 6 (54982188371601) box30300_14_gram130 box30300_14_gram143
private theorem box30300_14_gram129_checked : box30300_14_gram129.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram129_run box30300_14_gram129_left_eq box30300_14_gram129_right_eq box30300_14_gram130_checked box30300_14_gram143_checked

def box30300_14_gram128 : Tree 12 := .split 7 0x31404051b465a254654250425041 5 6 (81186014484492) box30300_14_gram129 box30300_14_gram156
private theorem box30300_14_gram128_checked : box30300_14_gram128.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram128_run box30300_14_gram128_left_eq box30300_14_gram128_right_eq box30300_14_gram129_checked box30300_14_gram156_checked

def box30300_14_gram0 : Tree 12 := .split 6 0x53206032326096b87263b063 4 5 (112611713634905) box30300_14_gram1 box30300_14_gram128
private theorem box30300_14_gram0_checked : box30300_14_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_start = true :=
  Tree.checkToFrom_split_eq box30300_14_gram0_run box30300_14_gram0_left_eq box30300_14_gram0_right_eq box30300_14_gram1_checked box30300_14_gram128_checked

def box30300_14 : CoherenceTree 12 := .box box30300_14_gram0

theorem box30300_14_checked : box30300_14.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30300_14_gram0)
    box30300_14_start_eq box30300_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
