module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram59
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram157
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram207
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram236
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram296
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram324
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram341
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram398
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram453
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram467
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram520
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram561
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.box36653_10_gram584

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_10_gram1 : Tree 11 := .split 0 0x0 0 8 (98743659251047) box36653_10_gram2 box36653_10_gram59
private theorem box36653_10_gram1_checked : box36653_10_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram1_run box36653_10_gram1_left_eq box36653_10_gram1_right_eq box36653_10_gram2_checked box36653_10_gram59_checked

def box36653_10_gram206 : Tree 11 := .split 0 0x0 0 8 (48642364048420) box36653_10_gram207 box36653_10_gram236
private theorem box36653_10_gram206_checked : box36653_10_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram156_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram206_run box36653_10_gram206_left_eq box36653_10_gram206_right_eq box36653_10_gram207_checked box36653_10_gram236_checked

def box36653_10_gram156 : Tree 11 := .split 0 0x0 0 5 (148844954453673) box36653_10_gram157 box36653_10_gram206
private theorem box36653_10_gram156_checked : box36653_10_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram155_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram156_run box36653_10_gram156_left_eq box36653_10_gram156_right_eq box36653_10_gram157_checked box36653_10_gram206_checked

def box36653_10_gram323 : Tree 11 := .split 0 0x0 0 8 (48642364048420) box36653_10_gram324 box36653_10_gram341
private theorem box36653_10_gram323_checked : box36653_10_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram295_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram323_run box36653_10_gram323_left_eq box36653_10_gram323_right_eq box36653_10_gram324_checked box36653_10_gram341_checked

def box36653_10_gram295 : Tree 11 := .split 0 0x0 0 5 (148844954453673) box36653_10_gram296 box36653_10_gram323
private theorem box36653_10_gram295_checked : box36653_10_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram155_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram295_run box36653_10_gram295_left_eq box36653_10_gram295_right_eq box36653_10_gram296_checked box36653_10_gram323_checked

def box36653_10_gram155 : Tree 11 := .split 0 0x0 5 8 (-98743659251047) box36653_10_gram156 box36653_10_gram295
private theorem box36653_10_gram155_checked : box36653_10_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram154_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram155_run box36653_10_gram155_left_eq box36653_10_gram155_right_eq box36653_10_gram156_checked box36653_10_gram295_checked

def box36653_10_gram397 : Tree 11 := .split 0 0x0 0 5 (148844954453673) box36653_10_gram398 box36653_10_gram453
private theorem box36653_10_gram397_checked : box36653_10_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram396_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram397_run box36653_10_gram397_left_eq box36653_10_gram397_right_eq box36653_10_gram398_checked box36653_10_gram453_checked

def box36653_10_gram519 : Tree 11 := .split 0 0x0 5 8 (-48642364048421) box36653_10_gram520 box36653_10_gram561
private theorem box36653_10_gram519_checked : box36653_10_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram518_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram519_run box36653_10_gram519_left_eq box36653_10_gram519_right_eq box36653_10_gram520_checked box36653_10_gram561_checked

def box36653_10_gram518 : Tree 11 := .split 0 0x0 0 8 (148844954453673) box36653_10_gram519 box36653_10_gram584
private theorem box36653_10_gram518_checked : box36653_10_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram466_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram518_run box36653_10_gram518_left_eq box36653_10_gram518_right_eq box36653_10_gram519_checked box36653_10_gram584_checked

def box36653_10_gram466 : Tree 11 := .split 0 0x0 0 5 (148844954453673) box36653_10_gram467 box36653_10_gram518
private theorem box36653_10_gram466_checked : box36653_10_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram396_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram466_run box36653_10_gram466_left_eq box36653_10_gram466_right_eq box36653_10_gram467_checked box36653_10_gram518_checked

def box36653_10_gram396 : Tree 11 := .split 0 0x0 5 8 (-98743659251047) box36653_10_gram397 box36653_10_gram466
private theorem box36653_10_gram396_checked : box36653_10_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram154_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram396_run box36653_10_gram396_left_eq box36653_10_gram396_right_eq box36653_10_gram397_checked box36653_10_gram466_checked

def box36653_10_gram154 : Tree 11 := .split 1 0x4051 0 8 (98743659251047) box36653_10_gram155 box36653_10_gram396
private theorem box36653_10_gram154_checked : box36653_10_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram154_run box36653_10_gram154_left_eq box36653_10_gram154_right_eq box36653_10_gram155_checked box36653_10_gram396_checked

def box36653_10_gram0 : Tree 11 := .split 3 0x603254a13260 0 5 (98743659251047) box36653_10_gram1 box36653_10_gram154
private theorem box36653_10_gram0_checked : box36653_10_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_start = true :=
  Tree.checkToFrom_split_eq box36653_10_gram0_run box36653_10_gram0_left_eq box36653_10_gram0_right_eq box36653_10_gram1_checked box36653_10_gram154_checked

def box36653_10 : CoherenceTree 11 := .box box36653_10_gram0

theorem box36653_10_checked : box36653_10.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box36653_10_gram0)
    box36653_10_start_eq box36653_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
