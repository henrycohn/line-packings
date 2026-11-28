module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram249
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram266
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram320
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram335
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.box12112_1_gram382

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_1_gram101 : Tree 12 := .split 2 0x86322130 3 6 (-14426060611487) box12112_1_gram102 box12112_1_gram121
private theorem box12112_1_gram101_checked : box12112_1_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram100_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram101_run box12112_1_gram101_left_eq box12112_1_gram101_right_eq box12112_1_gram102_checked box12112_1_gram121_checked

def box12112_1_gram100 : Tree 12 := .split 1 0x7283 2 3 (45718393557831) box12112_1_gram101 box12112_1_gram130
private theorem box12112_1_gram100_checked : box12112_1_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram99_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram100_run box12112_1_gram100_left_eq box12112_1_gram100_right_eq box12112_1_gram101_checked box12112_1_gram130_checked

def box12112_1_gram99 : Tree 12 := .split 1 0x6130 2 8 (-156654255211450) box12112_1_gram100 box12112_1_gram131
private theorem box12112_1_gram99_checked : box12112_1_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram99_run box12112_1_gram99_left_eq box12112_1_gram99_right_eq box12112_1_gram100_checked box12112_1_gram131_checked

def box12112_1_gram57 : Tree 12 := .split 1 0x6032 3 6 (-38713102795591) box12112_1_gram58 box12112_1_gram99
private theorem box12112_1_gram57_checked : box12112_1_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram57_run box12112_1_gram57_left_eq box12112_1_gram57_right_eq box12112_1_gram58_checked box12112_1_gram99_checked

def box12112_1_gram56 : Tree 12 := .split 1 0x3280 2 3 (77291723406200) box12112_1_gram57 box12112_1_gram168
private theorem box12112_1_gram56_checked : box12112_1_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram56_run box12112_1_gram56_left_eq box12112_1_gram56_right_eq box12112_1_gram57_checked box12112_1_gram168_checked

def box12112_1_gram169 : Tree 12 := .split 0 0x0 2 3 (81044436923085) box12112_1_gram170 box12112_1_gram223
private theorem box12112_1_gram169_checked : box12112_1_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram169_run box12112_1_gram169_left_eq box12112_1_gram169_right_eq box12112_1_gram170_checked box12112_1_gram223_checked

def box12112_1_gram55 : Tree 12 := .split 0 0x0 2 8 (-109151191377454) box12112_1_gram56 box12112_1_gram169
private theorem box12112_1_gram55_checked : box12112_1_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram55_run box12112_1_gram55_left_eq box12112_1_gram55_right_eq box12112_1_gram56_checked box12112_1_gram169_checked

def box12112_1_gram1 : Tree 12 := .split 0 0x0 3 6 (-87287187163798) box12112_1_gram2 box12112_1_gram55
private theorem box12112_1_gram1_checked : box12112_1_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram1_run box12112_1_gram1_left_eq box12112_1_gram1_right_eq box12112_1_gram2_checked box12112_1_gram55_checked

def box12112_1_gram248 : Tree 12 := .split 2 0x61306032 2 8 (-156654255211450) box12112_1_gram249 box12112_1_gram266
private theorem box12112_1_gram248_checked : box12112_1_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram248_run box12112_1_gram248_left_eq box12112_1_gram248_right_eq box12112_1_gram249_checked box12112_1_gram266_checked

def box12112_1_gram247 : Tree 12 := .split 0 0x0 3 6 (58435065940824) box12112_1_gram248 box12112_1_gram295
private theorem box12112_1_gram247_checked : box12112_1_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram247_run box12112_1_gram247_left_eq box12112_1_gram247_right_eq box12112_1_gram248_checked box12112_1_gram295_checked

def box12112_1_gram246 : Tree 12 := .split 0 0x0 2 3 (77291723406200) box12112_1_gram247 box12112_1_gram320
private theorem box12112_1_gram246_checked : box12112_1_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram246_run box12112_1_gram246_left_eq box12112_1_gram246_right_eq box12112_1_gram247_checked box12112_1_gram320_checked

def box12112_1_gram245 : Tree 12 := .split 0 0x0 2 8 (-109151191377454) box12112_1_gram246 box12112_1_gram335
private theorem box12112_1_gram245_checked : box12112_1_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram245_run box12112_1_gram245_left_eq box12112_1_gram245_right_eq box12112_1_gram246_checked box12112_1_gram335_checked

def box12112_1_gram244 : Tree 12 := .split 0 0x0 3 6 (107009150309031) box12112_1_gram245 box12112_1_gram382
private theorem box12112_1_gram244_checked : box12112_1_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram244_run box12112_1_gram244_left_eq box12112_1_gram244_right_eq box12112_1_gram245_checked box12112_1_gram382_checked

def box12112_1_gram0 : Tree 12 := .split 3 0x3210b3874031 3 6 (9860981572617) box12112_1_gram1 box12112_1_gram244
private theorem box12112_1_gram0_checked : box12112_1_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_start = true :=
  Tree.checkToFrom_split_eq box12112_1_gram0_run box12112_1_gram0_left_eq box12112_1_gram0_right_eq box12112_1_gram1_checked box12112_1_gram244_checked

def box12112_1 : CoherenceTree 12 := .box box12112_1_gram0

theorem box12112_1_checked : box12112_1.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (203972601091980, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (203972601091980, 204157319045446)) (t := box12112_1_gram0)
    box12112_1_start_eq box12112_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
