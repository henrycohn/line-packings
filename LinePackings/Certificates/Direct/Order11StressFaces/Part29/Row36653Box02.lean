module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.box36653_2_gram1
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.box36653_2_gram105
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.box36653_2_gram130
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.box36653_2_gram177
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.box36653_2_gram225
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.box36653_2_gram269
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.box36653_2_gram296

/-! # Gram checks for row 36653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_2_gram104 : Tree 11 := .split 0 0x0 0 5 (143861397634743) box36653_2_gram105 box36653_2_gram130
private theorem box36653_2_gram104_checked : box36653_2_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram104_run box36653_2_gram104_left_eq box36653_2_gram104_right_eq box36653_2_gram105_checked box36653_2_gram130_checked

def box36653_2_gram103 : Tree 11 := .split 0 0x0 5 8 (-92215466141151) box36653_2_gram104 box36653_2_gram177
private theorem box36653_2_gram103_checked : box36653_2_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram102_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram103_run box36653_2_gram103_left_eq box36653_2_gram103_right_eq box36653_2_gram104_checked box36653_2_gram177_checked

def box36653_2_gram268 : Tree 11 := .split 0 0x0 0 5 (143861397634743) box36653_2_gram269 box36653_2_gram296
private theorem box36653_2_gram268_checked : box36653_2_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram268_run box36653_2_gram268_left_eq box36653_2_gram268_right_eq box36653_2_gram269_checked box36653_2_gram296_checked

def box36653_2_gram224 : Tree 11 := .split 0 0x0 5 8 (-92215466141151) box36653_2_gram225 box36653_2_gram268
private theorem box36653_2_gram224_checked : box36653_2_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram102_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram224_run box36653_2_gram224_left_eq box36653_2_gram224_right_eq box36653_2_gram225_checked box36653_2_gram268_checked

def box36653_2_gram102 : Tree 11 := .split 1 0x4051 0 8 (92215466141150) box36653_2_gram103 box36653_2_gram224
private theorem box36653_2_gram102_checked : box36653_2_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram102_run box36653_2_gram102_left_eq box36653_2_gram102_right_eq box36653_2_gram103_checked box36653_2_gram224_checked

def box36653_2_gram0 : Tree 11 := .split 2 0x54a13260 0 5 (92215466141150) box36653_2_gram1 box36653_2_gram102
private theorem box36653_2_gram0_checked : box36653_2_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_start = true :=
  Tree.checkToFrom_split_eq box36653_2_gram0_run box36653_2_gram0_left_eq box36653_2_gram0_right_eq box36653_2_gram1_checked box36653_2_gram102_checked

def box36653_2 : CoherenceTree 11 := .box box36653_2_gram0

theorem box36653_2_checked : box36653_2.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box36653_2_gram0)
    box36653_2_start_eq box36653_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
