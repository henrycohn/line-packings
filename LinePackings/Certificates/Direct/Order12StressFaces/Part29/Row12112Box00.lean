module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram217
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram241
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram256
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram310
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.box12112_0_gram368

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_0_gram131 : Tree 12 := .split 0 0x0 2 3 (45428816781313) box12112_0_gram132 box12112_0_gram147
private theorem box12112_0_gram131_checked : box12112_0_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram99_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram131_run box12112_0_gram131_left_eq box12112_0_gram131_right_eq box12112_0_gram132_checked box12112_0_gram147_checked

def box12112_0_gram99 : Tree 12 := .split 2 0x86736130 2 8 (-156381920337463) box12112_0_gram100 box12112_0_gram131
private theorem box12112_0_gram99_checked : box12112_0_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram99_run box12112_0_gram99_left_eq box12112_0_gram99_right_eq box12112_0_gram100_checked box12112_0_gram131_checked

def box12112_0_gram57 : Tree 12 := .split 1 0x6032 3 6 (-39161985503971) box12112_0_gram58 box12112_0_gram99
private theorem box12112_0_gram57_checked : box12112_0_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram57_run box12112_0_gram57_left_eq box12112_0_gram57_right_eq box12112_0_gram58_checked box12112_0_gram99_checked

def box12112_0_gram56 : Tree 12 := .split 1 0x3280 2 3 (77247755488717) box12112_0_gram57 box12112_0_gram166
private theorem box12112_0_gram56_checked : box12112_0_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram56_run box12112_0_gram56_left_eq box12112_0_gram56_right_eq box12112_0_gram57_checked box12112_0_gram166_checked

def box12112_0_gram167 : Tree 12 := .split 0 0x0 2 3 (80642987213399) box12112_0_gram168 box12112_0_gram217
private theorem box12112_0_gram167_checked : box12112_0_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram167_run box12112_0_gram167_left_eq box12112_0_gram167_right_eq box12112_0_gram168_checked box12112_0_gram217_checked

def box12112_0_gram55 : Tree 12 := .split 0 0x0 2 8 (-108791239582945) box12112_0_gram56 box12112_0_gram167
private theorem box12112_0_gram55_checked : box12112_0_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram55_run box12112_0_gram55_left_eq box12112_0_gram55_right_eq box12112_0_gram56_checked box12112_0_gram167_checked

def box12112_0_gram1 : Tree 12 := .split 0 0x0 3 6 (-87788902823161) box12112_0_gram2 box12112_0_gram55
private theorem box12112_0_gram1_checked : box12112_0_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram1_run box12112_0_gram1_left_eq box12112_0_gram1_right_eq box12112_0_gram2_checked box12112_0_gram55_checked

def box12112_0_gram240 : Tree 12 := .split 2 0x61306032 2 8 (-156381920337463) box12112_0_gram241 box12112_0_gram256
private theorem box12112_0_gram240_checked : box12112_0_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram239_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram240_run box12112_0_gram240_left_eq box12112_0_gram240_right_eq box12112_0_gram241_checked box12112_0_gram256_checked

def box12112_0_gram239 : Tree 12 := .split 0 0x0 3 6 (58091849134409) box12112_0_gram240 box12112_0_gram285
private theorem box12112_0_gram239_checked : box12112_0_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram239_run box12112_0_gram239_left_eq box12112_0_gram239_right_eq box12112_0_gram240_checked box12112_0_gram285_checked

def box12112_0_gram238 : Tree 12 := .split 0 0x0 2 3 (77247755488717) box12112_0_gram239 box12112_0_gram310
private theorem box12112_0_gram238_checked : box12112_0_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram238_run box12112_0_gram238_left_eq box12112_0_gram238_right_eq box12112_0_gram239_checked box12112_0_gram310_checked

def box12112_0_gram237 : Tree 12 := .split 0 0x0 2 8 (-108791239582945) box12112_0_gram238 box12112_0_gram321
private theorem box12112_0_gram237_checked : box12112_0_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram236_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram237_run box12112_0_gram237_left_eq box12112_0_gram237_right_eq box12112_0_gram238_checked box12112_0_gram321_checked

def box12112_0_gram236 : Tree 12 := .split 0 0x0 3 6 (106718766453599) box12112_0_gram237 box12112_0_gram368
private theorem box12112_0_gram236_checked : box12112_0_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram236_run box12112_0_gram236_left_eq box12112_0_gram236_right_eq box12112_0_gram237_checked box12112_0_gram368_checked

def box12112_0_gram0 : Tree 12 := .split 3 0x3210b3874031 3 6 (9464931815219) box12112_0_gram1 box12112_0_gram236
private theorem box12112_0_gram0_checked : box12112_0_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_start = true :=
  Tree.checkToFrom_split_eq box12112_0_gram0_run box12112_0_gram0_left_eq box12112_0_gram0_right_eq box12112_0_gram1_checked box12112_0_gram236_checked

def box12112_0 : CoherenceTree 12 := .box box12112_0_gram0

theorem box12112_0_checked : box12112_0.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (203787883138514, 203972601091980) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 203972601091980)) (t := box12112_0_gram0)
    box12112_0_start_eq box12112_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
