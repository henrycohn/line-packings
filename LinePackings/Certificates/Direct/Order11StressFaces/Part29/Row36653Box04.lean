module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram41
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram121
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram146
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram193
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram248
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram285
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram303
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram337
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.box36653_4_gram378

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_4_gram1 : Tree 11 := .split 0 0x0 0 8 (93839636603959) box36653_4_gram2 box36653_4_gram41
private theorem box36653_4_gram1_checked : box36653_4_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram1_run box36653_4_gram1_left_eq box36653_4_gram1_right_eq box36653_4_gram2_checked box36653_4_gram41_checked

def box36653_4_gram120 : Tree 11 := .split 0 0x0 0 5 (145103347932143) box36653_4_gram121 box36653_4_gram146
private theorem box36653_4_gram120_checked : box36653_4_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram119_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram120_run box36653_4_gram120_left_eq box36653_4_gram120_right_eq box36653_4_gram121_checked box36653_4_gram146_checked

def box36653_4_gram119 : Tree 11 := .split 0 0x0 5 8 (-93839636603959) box36653_4_gram120 box36653_4_gram193
private theorem box36653_4_gram119_checked : box36653_4_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram118_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram119_run box36653_4_gram119_left_eq box36653_4_gram119_right_eq box36653_4_gram120_checked box36653_4_gram193_checked

def box36653_4_gram247 : Tree 11 := .split 0 0x0 0 5 (145103347932143) box36653_4_gram248 box36653_4_gram285
private theorem box36653_4_gram247_checked : box36653_4_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram246_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram247_run box36653_4_gram247_left_eq box36653_4_gram247_right_eq box36653_4_gram248_checked box36653_4_gram285_checked

def box36653_4_gram336 : Tree 11 := .split 2 0x40512150 0 8 (145103347932143) box36653_4_gram337 box36653_4_gram378
private theorem box36653_4_gram336_checked : box36653_4_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram302_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram336_run box36653_4_gram336_left_eq box36653_4_gram336_right_eq box36653_4_gram337_checked box36653_4_gram378_checked

def box36653_4_gram302 : Tree 11 := .split 0 0x0 0 5 (145103347932143) box36653_4_gram303 box36653_4_gram336
private theorem box36653_4_gram302_checked : box36653_4_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram246_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram302_run box36653_4_gram302_left_eq box36653_4_gram302_right_eq box36653_4_gram303_checked box36653_4_gram336_checked

def box36653_4_gram246 : Tree 11 := .split 0 0x0 5 8 (-93839636603959) box36653_4_gram247 box36653_4_gram302
private theorem box36653_4_gram246_checked : box36653_4_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram118_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram246_run box36653_4_gram246_left_eq box36653_4_gram246_right_eq box36653_4_gram247_checked box36653_4_gram302_checked

def box36653_4_gram118 : Tree 11 := .split 1 0x4051 0 8 (93839636603959) box36653_4_gram119 box36653_4_gram246
private theorem box36653_4_gram118_checked : box36653_4_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram118_run box36653_4_gram118_left_eq box36653_4_gram118_right_eq box36653_4_gram119_checked box36653_4_gram246_checked

def box36653_4_gram0 : Tree 11 := .split 4 0x3260603254a13260 0 5 (93839636603959) box36653_4_gram1 box36653_4_gram118
private theorem box36653_4_gram0_checked : box36653_4_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_start = true :=
  Tree.checkToFrom_split_eq box36653_4_gram0_run box36653_4_gram0_left_eq box36653_4_gram0_right_eq box36653_4_gram1_checked box36653_4_gram118_checked

def box36653_4 : CoherenceTree 11 := .box box36653_4_gram0

theorem box36653_4_checked : box36653_4.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box36653_4_gram0)
    box36653_4_start_eq box36653_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
