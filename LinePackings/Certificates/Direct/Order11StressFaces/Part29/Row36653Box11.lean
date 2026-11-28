module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram59
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram161
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram213
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram247
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram253
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram278
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram306
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram334
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram354
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram405
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram420
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram473
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram487
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram546
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram587
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.box36653_11_gram612

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_11_gram1 : Tree 11 := .split 0 0x0 0 8 (99565591750783) box36653_11_gram2 box36653_11_gram59
private theorem box36653_11_gram1_checked : box36653_11_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram1_run box36653_11_gram1_left_eq box36653_11_gram1_right_eq box36653_11_gram2_checked box36653_11_gram59_checked

def box36653_11_gram252 : Tree 11 := .split 0 0x0 0 5 (174423483979417) box36653_11_gram253 box36653_11_gram278
private theorem box36653_11_gram252_checked : box36653_11_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram246_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram252_run box36653_11_gram252_left_eq box36653_11_gram252_right_eq box36653_11_gram253_checked box36653_11_gram278_checked

def box36653_11_gram246 : Tree 11 := .split 0 0x0 5 8 (-149470853236540) box36653_11_gram247 box36653_11_gram252
private theorem box36653_11_gram246_checked : box36653_11_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram212_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram246_run box36653_11_gram246_left_eq box36653_11_gram246_right_eq box36653_11_gram247_checked box36653_11_gram252_checked

def box36653_11_gram212 : Tree 11 := .split 1 0x4051 0 8 (49660330265026) box36653_11_gram213 box36653_11_gram246
private theorem box36653_11_gram212_checked : box36653_11_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram160_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram212_run box36653_11_gram212_left_eq box36653_11_gram212_right_eq box36653_11_gram213_checked box36653_11_gram246_checked

def box36653_11_gram160 : Tree 11 := .split 0 0x0 0 5 (149470853236539) box36653_11_gram161 box36653_11_gram212
private theorem box36653_11_gram160_checked : box36653_11_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram159_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram160_run box36653_11_gram160_left_eq box36653_11_gram160_right_eq box36653_11_gram161_checked box36653_11_gram212_checked

def box36653_11_gram353 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram354 box36653_11_gram405
private theorem box36653_11_gram353_checked : box36653_11_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram333_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram353_run box36653_11_gram353_left_eq box36653_11_gram353_right_eq box36653_11_gram354_checked box36653_11_gram405_checked

def box36653_11_gram333 : Tree 11 := .split 0 0x0 0 8 (49660330265026) box36653_11_gram334 box36653_11_gram353
private theorem box36653_11_gram333_checked : box36653_11_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram305_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram333_run box36653_11_gram333_left_eq box36653_11_gram333_right_eq box36653_11_gram334_checked box36653_11_gram353_checked

def box36653_11_gram305 : Tree 11 := .split 0 0x0 0 5 (149470853236539) box36653_11_gram306 box36653_11_gram333
private theorem box36653_11_gram305_checked : box36653_11_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram159_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram305_run box36653_11_gram305_left_eq box36653_11_gram305_right_eq box36653_11_gram306_checked box36653_11_gram333_checked

def box36653_11_gram159 : Tree 11 := .split 0 0x0 5 8 (-99565591750783) box36653_11_gram160 box36653_11_gram305
private theorem box36653_11_gram159_checked : box36653_11_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram158_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram159_run box36653_11_gram159_left_eq box36653_11_gram159_right_eq box36653_11_gram160_checked box36653_11_gram305_checked

def box36653_11_gram419 : Tree 11 := .split 0 0x0 0 5 (149470853236539) box36653_11_gram420 box36653_11_gram473
private theorem box36653_11_gram419_checked : box36653_11_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram418_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram419_run box36653_11_gram419_left_eq box36653_11_gram419_right_eq box36653_11_gram420_checked box36653_11_gram473_checked

def box36653_11_gram545 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram546 box36653_11_gram587
private theorem box36653_11_gram545_checked : box36653_11_gram545.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram544_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram545_run box36653_11_gram545_left_eq box36653_11_gram545_right_eq box36653_11_gram546_checked box36653_11_gram587_checked

def box36653_11_gram544 : Tree 11 := .split 1 0x4051 0 8 (149470853236539) box36653_11_gram545 box36653_11_gram612
private theorem box36653_11_gram544_checked : box36653_11_gram544.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram486_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram544_run box36653_11_gram544_left_eq box36653_11_gram544_right_eq box36653_11_gram545_checked box36653_11_gram612_checked

def box36653_11_gram486 : Tree 11 := .split 0 0x0 0 5 (149470853236539) box36653_11_gram487 box36653_11_gram544
private theorem box36653_11_gram486_checked : box36653_11_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram418_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram486_run box36653_11_gram486_left_eq box36653_11_gram486_right_eq box36653_11_gram487_checked box36653_11_gram544_checked

def box36653_11_gram418 : Tree 11 := .split 0 0x0 5 8 (-99565591750783) box36653_11_gram419 box36653_11_gram486
private theorem box36653_11_gram418_checked : box36653_11_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram158_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram418_run box36653_11_gram418_left_eq box36653_11_gram418_right_eq box36653_11_gram419_checked box36653_11_gram486_checked

def box36653_11_gram158 : Tree 11 := .split 1 0x4051 0 8 (99565591750783) box36653_11_gram159 box36653_11_gram418
private theorem box36653_11_gram158_checked : box36653_11_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram158_run box36653_11_gram158_left_eq box36653_11_gram158_right_eq box36653_11_gram159_checked box36653_11_gram418_checked

def box36653_11_gram0 : Tree 11 := .split 3 0x603254a13260 0 5 (99565591750783) box36653_11_gram1 box36653_11_gram158
private theorem box36653_11_gram0_checked : box36653_11_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_start = true :=
  Tree.checkToFrom_split_eq box36653_11_gram0_run box36653_11_gram0_left_eq box36653_11_gram0_right_eq box36653_11_gram1_checked box36653_11_gram158_checked

def box36653_11 : CoherenceTree 11 := .box box36653_11_gram0

theorem box36653_11_checked : box36653_11.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (198946249656300, 199376114722296)) (t := box36653_11_gram0)
    box36653_11_start_eq box36653_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
