module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram265
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram278
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram287
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram318
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram336
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram351
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram368
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram369
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.box30328_13_gram386

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_13_gram3 : Tree 12 := .split 0 0x0 0 5 (67047317874557) box30328_13_gram4 box30328_13_gram13
private theorem box30328_13_gram3_checked : box30328_13_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram3_run box30328_13_gram3_left_eq box30328_13_gram3_right_eq box30328_13_gram4_checked box30328_13_gram13_checked

def box30328_13_gram2 : Tree 12 := .split 0 0x0 5 7 (-118623741222094) box30328_13_gram3 box30328_13_gram50
private theorem box30328_13_gram2_checked : box30328_13_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram2_run box30328_13_gram2_left_eq box30328_13_gram2_right_eq box30328_13_gram3_checked box30328_13_gram50_checked

def box30328_13_gram55 : Tree 12 := .split 1 0x8073 0 5 (67047317874557) box30328_13_gram56 box30328_13_gram63
private theorem box30328_13_gram55_checked : box30328_13_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram55_run box30328_13_gram55_left_eq box30328_13_gram55_right_eq box30328_13_gram56_checked box30328_13_gram63_checked

def box30328_13_gram54 : Tree 12 := .split 1 0x72a5 0 7 (159931728949547) box30328_13_gram55 box30328_13_gram92
private theorem box30328_13_gram54_checked : box30328_13_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram54_run box30328_13_gram54_left_eq box30328_13_gram54_right_eq box30328_13_gram55_checked box30328_13_gram92_checked

def box30328_13_gram53 : Tree 12 := .split 2 0xa0737230 5 7 (-118623741222094) box30328_13_gram54 box30328_13_gram93
private theorem box30328_13_gram53_checked : box30328_13_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram53_run box30328_13_gram53_left_eq box30328_13_gram53_right_eq box30328_13_gram54_checked box30328_13_gram93_checked

def box30328_13_gram1 : Tree 12 := .split 1 0xb051 0 7 (113489523412052) box30328_13_gram2 box30328_13_gram53
private theorem box30328_13_gram1_checked : box30328_13_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram1_run box30328_13_gram1_left_eq box30328_13_gram1_right_eq box30328_13_gram2_checked box30328_13_gram53_checked

def box30328_13_gram116 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (136710626180799) box30328_13_gram117 box30328_13_gram140
private theorem box30328_13_gram116_checked : box30328_13_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram116_run box30328_13_gram116_left_eq box30328_13_gram116_right_eq box30328_13_gram117_checked box30328_13_gram140_checked

def box30328_13_gram115 : Tree 12 := .split 0 0x0 5 7 (-162498837854569) box30328_13_gram116 box30328_13_gram159
private theorem box30328_13_gram115_checked : box30328_13_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram115_run box30328_13_gram115_left_eq box30328_13_gram115_right_eq box30328_13_gram116_checked box30328_13_gram159_checked

def box30328_13_gram103 : Tree 12 := .split 0 0x0 0 7 (67047317874557) box30328_13_gram104 box30328_13_gram115
private theorem box30328_13_gram103_checked : box30328_13_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram103_run box30328_13_gram103_left_eq box30328_13_gram103_right_eq box30328_13_gram104_checked box30328_13_gram115_checked

def box30328_13_gram183 : Tree 12 := .split 0 0x0 5 7 (-162498837854569) box30328_13_gram184 box30328_13_gram201
private theorem box30328_13_gram183_checked : box30328_13_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram182_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram183_run box30328_13_gram183_left_eq box30328_13_gram183_right_eq box30328_13_gram184_checked box30328_13_gram201_checked

def box30328_13_gram264 : Tree 12 := .split 2 0xb2512150 0 7 (90268420643304) box30328_13_gram265 box30328_13_gram278
private theorem box30328_13_gram264_checked : box30328_13_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram264_run box30328_13_gram264_left_eq box30328_13_gram264_right_eq box30328_13_gram265_checked box30328_13_gram278_checked

def box30328_13_gram242 : Tree 12 := .split 0 0x0 0 5 (183152831718295) box30328_13_gram243 box30328_13_gram264
private theorem box30328_13_gram242_checked : box30328_13_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram218_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram242_run box30328_13_gram242_left_eq box30328_13_gram242_right_eq box30328_13_gram243_checked box30328_13_gram264_checked

def box30328_13_gram218 : Tree 12 := .split 1 0xa073 5 7 (-162498837854569) box30328_13_gram219 box30328_13_gram242
private theorem box30328_13_gram218_checked : box30328_13_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram218_run box30328_13_gram218_left_eq box30328_13_gram218_right_eq box30328_13_gram219_checked box30328_13_gram242_checked

def box30328_13_gram182 : Tree 12 := .split 2 0x61206052 0 7 (67047317874557) box30328_13_gram183 box30328_13_gram218
private theorem box30328_13_gram182_checked : box30328_13_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram182_run box30328_13_gram182_left_eq box30328_13_gram182_right_eq box30328_13_gram183_checked box30328_13_gram218_checked

def box30328_13_gram102 : Tree 12 := .split 0 0x0 0 5 (159931728949547) box30328_13_gram103 box30328_13_gram182
private theorem box30328_13_gram102_checked : box30328_13_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram102_run box30328_13_gram102_left_eq box30328_13_gram102_right_eq box30328_13_gram103_checked box30328_13_gram182_checked

def box30328_13_gram101 : Tree 12 := .split 0 0x0 5 7 (-118623741222094) box30328_13_gram102 box30328_13_gram287
private theorem box30328_13_gram101_checked : box30328_13_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram101_run box30328_13_gram101_left_eq box30328_13_gram101_right_eq box30328_13_gram102_checked box30328_13_gram287_checked

def box30328_13_gram335 : Tree 12 := .split 1 0x65a7 0 5 (136710626180799) box30328_13_gram336 box30328_13_gram351
private theorem box30328_13_gram335_checked : box30328_13_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram317_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram335_run box30328_13_gram335_left_eq box30328_13_gram335_right_eq box30328_13_gram336_checked box30328_13_gram351_checked

def box30328_13_gram317 : Tree 12 := .split 1 0x8073 5 7 (-162498837854569) box30328_13_gram318 box30328_13_gram335
private theorem box30328_13_gram317_checked : box30328_13_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram317_run box30328_13_gram317_left_eq box30328_13_gram317_right_eq box30328_13_gram318_checked box30328_13_gram335_checked

def box30328_13_gram316 : Tree 12 := .split 0 0x0 0 7 (159931728949547) box30328_13_gram317 box30328_13_gram368
private theorem box30328_13_gram316_checked : box30328_13_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram315_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram316_run box30328_13_gram316_left_eq box30328_13_gram316_right_eq box30328_13_gram317_checked box30328_13_gram368_checked

def box30328_13_gram315 : Tree 12 := .split 1 0x72a5 0 5 (159931728949547) box30328_13_gram316 box30328_13_gram369
private theorem box30328_13_gram315_checked : box30328_13_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram315_run box30328_13_gram315_left_eq box30328_13_gram315_right_eq box30328_13_gram316_checked box30328_13_gram369_checked

def box30328_13_gram314 : Tree 12 := .split 2 0xa0737230 5 7 (-118623741222094) box30328_13_gram315 box30328_13_gram386
private theorem box30328_13_gram314_checked : box30328_13_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram314_run box30328_13_gram314_left_eq box30328_13_gram314_right_eq box30328_13_gram315_checked box30328_13_gram386_checked

def box30328_13_gram100 : Tree 12 := .split 0 0x0 0 7 (113489523412052) box30328_13_gram101 box30328_13_gram314
private theorem box30328_13_gram100_checked : box30328_13_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram100_run box30328_13_gram100_left_eq box30328_13_gram100_right_eq box30328_13_gram101_checked box30328_13_gram314_checked

def box30328_13_gram0 : Tree 12 := .split 0 0x0 0 5 (113489523412052) box30328_13_gram1 box30328_13_gram100
private theorem box30328_13_gram0_checked : box30328_13_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_start = true :=
  Tree.checkToFrom_split_eq box30328_13_gram0_run box30328_13_gram0_left_eq box30328_13_gram0_right_eq box30328_13_gram1_checked box30328_13_gram100_checked

def box30328_13 : CoherenceTree 12 := .box box30328_13_gram0

theorem box30328_13_checked : box30328_13.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (206189216533576, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (206189216533576, 206373934487043)) (t := box30328_13_gram0)
    box30328_13_start_eq box30328_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
