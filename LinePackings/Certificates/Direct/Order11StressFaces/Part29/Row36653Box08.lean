module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram47
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram137
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram179
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram200
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram252
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram274
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram291
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram339
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram403
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram450
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram495
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.box36653_8_gram516

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_8_gram1 : Tree 11 := .split 0 0x0 0 8 (97103733158908) box36653_8_gram2 box36653_8_gram47
private theorem box36653_8_gram1_checked : box36653_8_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram1_run box36653_8_gram1_left_eq box36653_8_gram1_right_eq box36653_8_gram2_checked box36653_8_gram47_checked

def box36653_8_gram178 : Tree 11 := .split 0 0x0 0 8 (46612339976207) box36653_8_gram179 box36653_8_gram200
private theorem box36653_8_gram178_checked : box36653_8_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram136_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram178_run box36653_8_gram178_left_eq box36653_8_gram178_right_eq box36653_8_gram179_checked box36653_8_gram200_checked

def box36653_8_gram136 : Tree 11 := .split 0 0x0 0 5 (147595126341609) box36653_8_gram137 box36653_8_gram178
private theorem box36653_8_gram136_checked : box36653_8_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram135_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram136_run box36653_8_gram136_left_eq box36653_8_gram136_right_eq box36653_8_gram137_checked box36653_8_gram178_checked

def box36653_8_gram273 : Tree 11 := .split 0 0x0 0 8 (46612339976207) box36653_8_gram274 box36653_8_gram291
private theorem box36653_8_gram273_checked : box36653_8_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram251_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram273_run box36653_8_gram273_left_eq box36653_8_gram273_right_eq box36653_8_gram274_checked box36653_8_gram291_checked

def box36653_8_gram251 : Tree 11 := .split 0 0x0 0 5 (147595126341609) box36653_8_gram252 box36653_8_gram273
private theorem box36653_8_gram251_checked : box36653_8_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram135_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram251_run box36653_8_gram251_left_eq box36653_8_gram251_right_eq box36653_8_gram252_checked box36653_8_gram273_checked

def box36653_8_gram135 : Tree 11 := .split 0 0x0 5 8 (-97103733158908) box36653_8_gram136 box36653_8_gram251
private theorem box36653_8_gram135_checked : box36653_8_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram134_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram135_run box36653_8_gram135_left_eq box36653_8_gram135_right_eq box36653_8_gram136_checked box36653_8_gram251_checked

def box36653_8_gram449 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram450 box36653_8_gram495
private theorem box36653_8_gram449_checked : box36653_8_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram448_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram449_run box36653_8_gram449_left_eq box36653_8_gram449_right_eq box36653_8_gram450_checked box36653_8_gram495_checked

def box36653_8_gram448 : Tree 11 := .split 0 0x0 0 8 (147595126341609) box36653_8_gram449 box36653_8_gram516
private theorem box36653_8_gram448_checked : box36653_8_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram402_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram448_run box36653_8_gram448_left_eq box36653_8_gram448_right_eq box36653_8_gram449_checked box36653_8_gram516_checked

def box36653_8_gram402 : Tree 11 := .split 0 0x0 0 5 (147595126341609) box36653_8_gram403 box36653_8_gram448
private theorem box36653_8_gram402_checked : box36653_8_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram338_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram402_run box36653_8_gram402_left_eq box36653_8_gram402_right_eq box36653_8_gram403_checked box36653_8_gram448_checked

def box36653_8_gram338 : Tree 11 := .split 0 0x0 5 8 (-97103733158908) box36653_8_gram339 box36653_8_gram402
private theorem box36653_8_gram338_checked : box36653_8_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram134_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram338_run box36653_8_gram338_left_eq box36653_8_gram338_right_eq box36653_8_gram339_checked box36653_8_gram402_checked

def box36653_8_gram134 : Tree 11 := .split 1 0x4051 0 8 (97103733158908) box36653_8_gram135 box36653_8_gram338
private theorem box36653_8_gram134_checked : box36653_8_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram134_run box36653_8_gram134_left_eq box36653_8_gram134_right_eq box36653_8_gram135_checked box36653_8_gram338_checked

def box36653_8_gram0 : Tree 11 := .split 4 0x3260603254a13260 0 5 (97103733158908) box36653_8_gram1 box36653_8_gram134
private theorem box36653_8_gram0_checked : box36653_8_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_start = true :=
  Tree.checkToFrom_split_eq box36653_8_gram0_run box36653_8_gram0_left_eq box36653_8_gram0_right_eq box36653_8_gram1_checked box36653_8_gram134_checked

def box36653_8 : CoherenceTree 11 := .box box36653_8_gram0

theorem box36653_8_checked : box36653_8.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (197656654458315, 198086519524310)) (t := box36653_8_gram0)
    box36653_8_start_eq box36653_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
