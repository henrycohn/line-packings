module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram53
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram143
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram183
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram207
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram213
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram232
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram258
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram282
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram335
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram352
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram399
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram415
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram462
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram505
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.box36653_9_gram528

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_9_gram1 : Tree 11 := .split 2 0x21505320 0 8 (97923039720421) box36653_9_gram2 box36653_9_gram53
private theorem box36653_9_gram1_checked : box36653_9_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram1_run box36653_9_gram1_left_eq box36653_9_gram1_right_eq box36653_9_gram2_checked box36653_9_gram53_checked

def box36653_9_gram212 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram213 box36653_9_gram232
private theorem box36653_9_gram212_checked : box36653_9_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram206_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram212_run box36653_9_gram212_left_eq box36653_9_gram212_right_eq box36653_9_gram213_checked box36653_9_gram232_checked

def box36653_9_gram206 : Tree 11 := .split 1 0xa083 5 8 (-148219712155364) box36653_9_gram207 box36653_9_gram212
private theorem box36653_9_gram206_checked : box36653_9_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram182_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram206_run box36653_9_gram206_left_eq box36653_9_gram206_right_eq box36653_9_gram207_checked box36653_9_gram212_checked

def box36653_9_gram182 : Tree 11 := .split 1 0x4051 0 8 (47626367285479) box36653_9_gram183 box36653_9_gram206
private theorem box36653_9_gram182_checked : box36653_9_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram142_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram182_run box36653_9_gram182_left_eq box36653_9_gram182_right_eq box36653_9_gram183_checked box36653_9_gram206_checked

def box36653_9_gram142 : Tree 11 := .split 0 0x0 0 5 (148219712155363) box36653_9_gram143 box36653_9_gram182
private theorem box36653_9_gram142_checked : box36653_9_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram141_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram142_run box36653_9_gram142_left_eq box36653_9_gram142_right_eq box36653_9_gram143_checked box36653_9_gram182_checked

def box36653_9_gram281 : Tree 11 := .split 1 0x4051 5 8 (-47626367285480) box36653_9_gram282 box36653_9_gram335
private theorem box36653_9_gram281_checked : box36653_9_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram257_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram281_run box36653_9_gram281_left_eq box36653_9_gram281_right_eq box36653_9_gram282_checked box36653_9_gram335_checked

def box36653_9_gram257 : Tree 11 := .split 0 0x0 0 5 (148219712155363) box36653_9_gram258 box36653_9_gram281
private theorem box36653_9_gram257_checked : box36653_9_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram257_run box36653_9_gram257_left_eq box36653_9_gram257_right_eq box36653_9_gram258_checked box36653_9_gram281_checked

def box36653_9_gram141 : Tree 11 := .split 0 0x0 5 8 (-97923039720422) box36653_9_gram142 box36653_9_gram257
private theorem box36653_9_gram141_checked : box36653_9_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram140_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram141_run box36653_9_gram141_left_eq box36653_9_gram141_right_eq box36653_9_gram142_checked box36653_9_gram257_checked

def box36653_9_gram351 : Tree 11 := .split 0 0x0 0 5 (148219712155363) box36653_9_gram352 box36653_9_gram399
private theorem box36653_9_gram351_checked : box36653_9_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram350_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram351_run box36653_9_gram351_left_eq box36653_9_gram351_right_eq box36653_9_gram352_checked box36653_9_gram399_checked

def box36653_9_gram461 : Tree 11 := .split 0 0x0 5 8 (-47626367285480) box36653_9_gram462 box36653_9_gram505
private theorem box36653_9_gram461_checked : box36653_9_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram460_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram461_run box36653_9_gram461_left_eq box36653_9_gram461_right_eq box36653_9_gram462_checked box36653_9_gram505_checked

def box36653_9_gram460 : Tree 11 := .split 1 0x4051 0 8 (148219712155363) box36653_9_gram461 box36653_9_gram528
private theorem box36653_9_gram460_checked : box36653_9_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram414_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram460_run box36653_9_gram460_left_eq box36653_9_gram460_right_eq box36653_9_gram461_checked box36653_9_gram528_checked

def box36653_9_gram414 : Tree 11 := .split 0 0x0 0 5 (148219712155363) box36653_9_gram415 box36653_9_gram460
private theorem box36653_9_gram414_checked : box36653_9_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram350_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram414_run box36653_9_gram414_left_eq box36653_9_gram414_right_eq box36653_9_gram415_checked box36653_9_gram460_checked

def box36653_9_gram350 : Tree 11 := .split 0 0x0 5 8 (-97923039720422) box36653_9_gram351 box36653_9_gram414
private theorem box36653_9_gram350_checked : box36653_9_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram140_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram350_run box36653_9_gram350_left_eq box36653_9_gram350_right_eq box36653_9_gram351_checked box36653_9_gram414_checked

def box36653_9_gram140 : Tree 11 := .split 1 0x4051 0 8 (97923039720421) box36653_9_gram141 box36653_9_gram350
private theorem box36653_9_gram140_checked : box36653_9_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram140_run box36653_9_gram140_left_eq box36653_9_gram140_right_eq box36653_9_gram141_checked box36653_9_gram350_checked

def box36653_9_gram0 : Tree 11 := .split 4 0x3260603254a13260 0 5 (97923039720421) box36653_9_gram1 box36653_9_gram140
private theorem box36653_9_gram0_checked : box36653_9_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_start = true :=
  Tree.checkToFrom_split_eq box36653_9_gram0_run box36653_9_gram0_left_eq box36653_9_gram0_right_eq box36653_9_gram1_checked box36653_9_gram140_checked

def box36653_9 : CoherenceTree 11 := .box box36653_9_gram0

theorem box36653_9_checked : box36653_9.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (198086519524310, 198516384590305)) (t := box36653_9_gram0)
    box36653_9_start_eq box36653_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
