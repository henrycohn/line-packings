module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.box21998_12_gram92

/-! # Gram checks for row 21998 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21998_12_gram35 : Tree 12 := .split 0 0x0 0 8 (186348308375781) box21998_12_gram36 box21998_12_gram45
private theorem box21998_12_gram35_checked : box21998_12_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram35_run box21998_12_gram35_left_eq box21998_12_gram35_right_eq box21998_12_gram36_checked box21998_12_gram45_checked

def box21998_12_gram21 : Tree 12 := .split 2 0x71208230 2 8 (74496415188510) box21998_12_gram22 box21998_12_gram35
private theorem box21998_12_gram21_checked : box21998_12_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram21_run box21998_12_gram21_left_eq box21998_12_gram21_right_eq box21998_12_gram22_checked box21998_12_gram35_checked

def box21998_12_gram3 : Tree 12 := .split 0 0x0 0 8 (164106066822922) box21998_12_gram4 box21998_12_gram21
private theorem box21998_12_gram3_checked : box21998_12_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram3_run box21998_12_gram3_left_eq box21998_12_gram3_right_eq box21998_12_gram4_checked box21998_12_gram21_checked

def box21998_12_gram76 : Tree 12 := .split 0 0x0 0 8 (197469429152210) box21998_12_gram77 box21998_12_gram82
private theorem box21998_12_gram76_checked : box21998_12_gram76.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram76_run box21998_12_gram76_left_eq box21998_12_gram76_right_eq box21998_12_gram77_checked box21998_12_gram82_checked

def box21998_12_gram75 : Tree 12 := .split 5 0x91309083918081308410 2 8 (137778277246952) box21998_12_gram76 box21998_12_gram89
private theorem box21998_12_gram75_checked : box21998_12_gram75.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram75_run box21998_12_gram75_left_eq box21998_12_gram75_right_eq box21998_12_gram76_checked box21998_12_gram89_checked

def box21998_12_gram69 : Tree 12 := .split 1 0x7120 0 8 (186348308375781) box21998_12_gram70 box21998_12_gram75
private theorem box21998_12_gram69_checked : box21998_12_gram69.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram69_run box21998_12_gram69_left_eq box21998_12_gram69_right_eq box21998_12_gram70_checked box21998_12_gram75_checked

def box21998_12_gram68 : Tree 12 := .split 0 0x0 2 8 (160016300399451) box21998_12_gram69 box21998_12_gram92
private theorem box21998_12_gram68_checked : box21998_12_gram68.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram68_run box21998_12_gram68_left_eq box21998_12_gram68_right_eq box21998_12_gram69_checked box21998_12_gram92_checked

def box21998_12_gram66 : Tree 12 := .split 0 0x0 0 8 (164106066822922) box21998_12_gram67 box21998_12_gram68
private theorem box21998_12_gram66_checked : box21998_12_gram66.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram66_run box21998_12_gram66_left_eq box21998_12_gram66_right_eq box21998_12_gram67_checked box21998_12_gram68_checked

def box21998_12_gram2 : Tree 12 := .split 1 0x5021 2 8 (115540254094453) box21998_12_gram3 box21998_12_gram66
private theorem box21998_12_gram2_checked : box21998_12_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram2_run box21998_12_gram2_left_eq box21998_12_gram2_right_eq box21998_12_gram3_checked box21998_12_gram66_checked

def box21998_12_gram0 : Tree 12 := .split 23 0x2130321021533210b253215321303210215321303210b275b7532153213032107398b09321533251853121303210 0 8 (119621583717204) box21998_12_gram1 box21998_12_gram2
private theorem box21998_12_gram0_checked : box21998_12_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_start = true :=
  Tree.checkToFrom_split_eq box21998_12_gram0_run box21998_12_gram0_left_eq box21998_12_gram0_right_eq box21998_12_gram1_checked box21998_12_gram2_checked

def box21998_12 : CoherenceTree 12 := .box box21998_12_gram0

theorem box21998_12_checked : box21998_12.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21998_12_gram0)
    box21998_12_start_eq box21998_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
