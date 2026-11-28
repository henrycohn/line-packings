module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram234
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram257
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.box12133_12_gram300

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_12_gram29 : Tree 12 := .split 0 0x0 1 8 (75137100611486) box12133_12_gram30 box12133_12_gram41
private theorem box12133_12_gram29_checked : box12133_12_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram29_run box12133_12_gram29_left_eq box12133_12_gram29_right_eq box12133_12_gram30_checked box12133_12_gram41_checked

def box12133_12_gram3 : Tree 12 := .split 1 0x4081 1 10 (72088758595503) box12133_12_gram4 box12133_12_gram29
private theorem box12133_12_gram3_checked : box12133_12_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram3_run box12133_12_gram3_left_eq box12133_12_gram3_right_eq box12133_12_gram4_checked box12133_12_gram29_checked

def box12133_12_gram2 : Tree 12 := .split 0 0x0 4 8 (102312193020560) box12133_12_gram3 box12133_12_gram84
private theorem box12133_12_gram2_checked : box12133_12_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram2_run box12133_12_gram2_left_eq box12133_12_gram2_right_eq box12133_12_gram3_checked box12133_12_gram84_checked

def box12133_12_gram88 : Tree 12 := .split 0 0x0 4 8 (64450177252509) box12133_12_gram89 box12133_12_gram134
private theorem box12133_12_gram88_checked : box12133_12_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram88_run box12133_12_gram88_left_eq box12133_12_gram88_right_eq box12133_12_gram89_checked box12133_12_gram134_checked

def box12133_12_gram159 : Tree 12 := .split 1 0xb498 1 10 (49338460039980) box12133_12_gram160 box12133_12_gram183
private theorem box12133_12_gram159_checked : box12133_12_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram149_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram159_run box12133_12_gram159_left_eq box12133_12_gram159_right_eq box12133_12_gram160_checked box12133_12_gram183_checked

def box12133_12_gram149 : Tree 12 := .split 1 0x8431 4 8 (67882384651564) box12133_12_gram150 box12133_12_gram159
private theorem box12133_12_gram149_checked : box12133_12_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram87_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram149_run box12133_12_gram149_left_eq box12133_12_gram149_right_eq box12133_12_gram150_checked box12133_12_gram159_checked

def box12133_12_gram87 : Tree 12 := .split 0 0x0 1 8 (164106066822922) box12133_12_gram88 box12133_12_gram149
private theorem box12133_12_gram87_checked : box12133_12_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram87_run box12133_12_gram87_left_eq box12133_12_gram87_right_eq box12133_12_gram88_checked box12133_12_gram149_checked

def box12133_12_gram190 : Tree 12 := .split 0 0x0 1 8 (164106066822922) box12133_12_gram191 box12133_12_gram234
private theorem box12133_12_gram190_checked : box12133_12_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram190_run box12133_12_gram190_left_eq box12133_12_gram190_right_eq box12133_12_gram191_checked box12133_12_gram234_checked

def box12133_12_gram86 : Tree 12 := .split 0 0x0 1 10 (72088758595503) box12133_12_gram87 box12133_12_gram190
private theorem box12133_12_gram86_checked : box12133_12_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram86_run box12133_12_gram86_left_eq box12133_12_gram86_right_eq box12133_12_gram87_checked box12133_12_gram190_checked

def box12133_12_gram85 : Tree 12 := .split 0 0x0 4 8 (102312193020560) box12133_12_gram86 box12133_12_gram255
private theorem box12133_12_gram85_checked : box12133_12_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram85_run box12133_12_gram85_left_eq box12133_12_gram85_right_eq box12133_12_gram86_checked box12133_12_gram255_checked

def box12133_12_gram1 : Tree 12 := .split 0 0x0 1 8 (119621583717204) box12133_12_gram2 box12133_12_gram85
private theorem box12133_12_gram1_checked : box12133_12_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram1_run box12133_12_gram1_left_eq box12133_12_gram1_right_eq box12133_12_gram2_checked box12133_12_gram85_checked

def box12133_12_gram256 : Tree 12 := .split 2 0x91a451a4 1 8 (119621583717204) box12133_12_gram257 box12133_12_gram300
private theorem box12133_12_gram256_checked : box12133_12_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram256_run box12133_12_gram256_left_eq box12133_12_gram256_right_eq box12133_12_gram257_checked box12133_12_gram300_checked

def box12133_12_gram0 : Tree 12 := .split 15 0x6120213032102130321021303210213032102130321084b987b3b083b173 1 10 (117589355706549) box12133_12_gram1 box12133_12_gram256
private theorem box12133_12_gram0_checked : box12133_12_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_start = true :=
  Tree.checkToFrom_split_eq box12133_12_gram0_run box12133_12_gram0_left_eq box12133_12_gram0_right_eq box12133_12_gram1_checked box12133_12_gram256_checked

def box12133_12 : CoherenceTree 12 := .box box12133_12_gram0

theorem box12133_12_checked : box12133_12.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12133_12_gram0)
    box12133_12_start_eq box12133_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
