module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.box27919_13_gram168

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_13_gram32 : Tree 12 := .split 2 0x43755471 3 7 (38884992314176) box27919_13_gram33 box27919_13_gram42
private theorem box27919_13_gram32_checked : box27919_13_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram32_run box27919_13_gram32_left_eq box27919_13_gram32_right_eq box27919_13_gram33_checked box27919_13_gram42_checked

def box27919_13_gram18 : Tree 12 := .split 1 0x9783 1 7 (-93328210768595) box27919_13_gram19 box27919_13_gram32
private theorem box27919_13_gram18_checked : box27919_13_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram18_run box27919_13_gram18_left_eq box27919_13_gram18_right_eq box27919_13_gram19_checked box27919_13_gram32_checked

def box27919_13_gram58 : Tree 12 := .split 11 0x4350502121303210b175978385b2b781547182713271 3 7 (61290392737872) box27919_13_gram59 box27919_13_gram70
private theorem box27919_13_gram58_checked : box27919_13_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram58_run box27919_13_gram58_left_eq box27919_13_gram58_right_eq box27919_13_gram59_checked box27919_13_gram70_checked

def box27919_13_gram83 : Tree 12 := .split 3 0x978343755471 3 7 (61290392737872) box27919_13_gram84 box27919_13_gram101
private theorem box27919_13_gram83_checked : box27919_13_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram83_run box27919_13_gram83_left_eq box27919_13_gram83_right_eq box27919_13_gram84_checked box27919_13_gram101_checked

def box27919_13_gram57 : Tree 12 := .split 0 0x0 1 7 (-93328210768595) box27919_13_gram58 box27919_13_gram83
private theorem box27919_13_gram57_checked : box27919_13_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram57_run box27919_13_gram57_left_eq box27919_13_gram57_right_eq box27919_13_gram58_checked box27919_13_gram83_checked

def box27919_13_gram17 : Tree 12 := .split 0 0x0 3 7 (50087692526024) box27919_13_gram18 box27919_13_gram57
private theorem box27919_13_gram17_checked : box27919_13_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram17_run box27919_13_gram17_left_eq box27919_13_gram17_right_eq box27919_13_gram18_checked box27919_13_gram57_checked

def box27919_13_gram16 : Tree 12 := .split 0 0x0 1 7 (-71446237879839) box27919_13_gram17 box27919_13_gram118
private theorem box27919_13_gram16_checked : box27919_13_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram16_run box27919_13_gram16_left_eq box27919_13_gram16_right_eq box27919_13_gram17_checked box27919_13_gram118_checked

def box27919_13_gram133 : Tree 12 := .split 3 0x854181735471 3 7 (83695793161568) box27919_13_gram134 box27919_13_gram149
private theorem box27919_13_gram133_checked : box27919_13_gram133.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram133_run box27919_13_gram133_left_eq box27919_13_gram133_right_eq box27919_13_gram134_checked box27919_13_gram149_checked

def box27919_13_gram121 : Tree 12 := .split 0 0x0 1 7 (-93328210768595) box27919_13_gram122 box27919_13_gram133
private theorem box27919_13_gram121_checked : box27919_13_gram121.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram120_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram121_run box27919_13_gram121_left_eq box27919_13_gram121_right_eq box27919_13_gram122_checked box27919_13_gram133_checked

def box27919_13_gram120 : Tree 12 := .split 1 0x8271 3 7 (94898493373416) box27919_13_gram121 box27919_13_gram160
private theorem box27919_13_gram120_checked : box27919_13_gram120.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram119_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram120_run box27919_13_gram120_left_eq box27919_13_gram120_right_eq box27919_13_gram121_checked box27919_13_gram160_checked

def box27919_13_gram119 : Tree 12 := .split 0 0x0 1 7 (-71446237879839) box27919_13_gram120 box27919_13_gram167
private theorem box27919_13_gram119_checked : box27919_13_gram119.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram119_run box27919_13_gram119_left_eq box27919_13_gram119_right_eq box27919_13_gram120_checked box27919_13_gram167_checked

def box27919_13_gram15 : Tree 12 := .split 0 0x0 3 7 (72493092949720) box27919_13_gram16 box27919_13_gram119
private theorem box27919_13_gram15_checked : box27919_13_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram15_run box27919_13_gram15_left_eq box27919_13_gram15_right_eq box27919_13_gram16_checked box27919_13_gram119_checked

def box27919_13_gram1 : Tree 12 := .split 0 0x0 1 7 (-115210183657350) box27919_13_gram2 box27919_13_gram15
private theorem box27919_13_gram1_checked : box27919_13_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram1_run box27919_13_gram1_left_eq box27919_13_gram1_right_eq box27919_13_gram2_checked box27919_13_gram15_checked

def box27919_13_gram0 : Tree 12 := .split 2 0x92b5b152 3 7 (117303893797112) box27919_13_gram1 box27919_13_gram168
private theorem box27919_13_gram0_checked : box27919_13_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_start = true :=
  Tree.checkToFrom_split_eq box27919_13_gram0_run box27919_13_gram0_left_eq box27919_13_gram0_right_eq box27919_13_gram1_checked box27919_13_gram168_checked

def box27919_13 : CoherenceTree 12 := .box box27919_13_gram0

theorem box27919_13_checked : box27919_13.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27919_13_gram0)
    box27919_13_start_eq box27919_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
