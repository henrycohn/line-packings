module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram264
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram287
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.box12133_15_gram328

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_15_gram43 : Tree 12 := .split 0 0x0 4 8 (67289080423830) box12133_15_gram44 box12133_15_gram81
private theorem box12133_15_gram43_checked : box12133_15_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram43_run box12133_15_gram43_left_eq box12133_15_gram43_right_eq box12133_15_gram44_checked box12133_15_gram81_checked

def box12133_15_gram31 : Tree 12 := .split 0 0x0 1 8 (77740127095028) box12133_15_gram32 box12133_15_gram43
private theorem box12133_15_gram31_checked : box12133_15_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram31_run box12133_15_gram31_left_eq box12133_15_gram31_right_eq box12133_15_gram32_checked box12133_15_gram43_checked

def box12133_15_gram3 : Tree 12 := .split 1 0x4081 1 10 (74831993377561) box12133_15_gram4 box12133_15_gram31
private theorem box12133_15_gram3_checked : box12133_15_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram3_run box12133_15_gram3_left_eq box12133_15_gram3_right_eq box12133_15_gram4_checked box12133_15_gram31_checked

def box12133_15_gram2 : Tree 12 := .split 0 0x0 4 8 (104701788894059) box12133_15_gram3 box12133_15_gram88
private theorem box12133_15_gram2_checked : box12133_15_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram2_run box12133_15_gram2_left_eq box12133_15_gram2_right_eq box12133_15_gram3_checked box12133_15_gram88_checked

def box12133_15_gram93 : Tree 12 := .split 1 0x9184 1 10 (52354182665581) box12133_15_gram94 box12133_15_gram119
private theorem box12133_15_gram93_checked : box12133_15_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram93_run box12133_15_gram93_left_eq box12133_15_gram93_right_eq box12133_15_gram94_checked box12133_15_gram119_checked

def box12133_15_gram92 : Tree 12 := .split 0 0x0 4 8 (67289080423830) box12133_15_gram93 box12133_15_gram144
private theorem box12133_15_gram92_checked : box12133_15_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram92_run box12133_15_gram92_left_eq box12133_15_gram92_right_eq box12133_15_gram93_checked box12133_15_gram144_checked

def box12133_15_gram180 : Tree 12 := .split 1 0x42a1 1 8 (187705735890370) box12133_15_gram181 box12133_15_gram196
private theorem box12133_15_gram180_checked : box12133_15_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram179_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram180_run box12133_15_gram180_left_eq box12133_15_gram180_right_eq box12133_15_gram181_checked box12133_15_gram196_checked

def box12133_15_gram179 : Tree 12 := .split 1 0xb498 1 10 (52354182665581) box12133_15_gram180 box12133_15_gram207
private theorem box12133_15_gram179_checked : box12133_15_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram165_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram179_run box12133_15_gram179_left_eq box12133_15_gram179_right_eq box12133_15_gram180_checked box12133_15_gram207_checked

def box12133_15_gram165 : Tree 12 := .split 1 0x8431 4 8 (70360214147076) box12133_15_gram166 box12133_15_gram179
private theorem box12133_15_gram165_checked : box12133_15_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram165_run box12133_15_gram165_left_eq box12133_15_gram165_right_eq box12133_15_gram166_checked box12133_15_gram179_checked

def box12133_15_gram91 : Tree 12 := .split 0 0x0 1 8 (165712614131302) box12133_15_gram92 box12133_15_gram165
private theorem box12133_15_gram91_checked : box12133_15_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram91_run box12133_15_gram91_left_eq box12133_15_gram91_right_eq box12133_15_gram92_checked box12133_15_gram165_checked

def box12133_15_gram218 : Tree 12 := .split 0 0x0 1 8 (165712614131302) box12133_15_gram219 box12133_15_gram264
private theorem box12133_15_gram218_checked : box12133_15_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram218_run box12133_15_gram218_left_eq box12133_15_gram218_right_eq box12133_15_gram219_checked box12133_15_gram264_checked

def box12133_15_gram90 : Tree 12 := .split 0 0x0 1 10 (74831993377561) box12133_15_gram91 box12133_15_gram218
private theorem box12133_15_gram90_checked : box12133_15_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram90_run box12133_15_gram90_left_eq box12133_15_gram90_right_eq box12133_15_gram91_checked box12133_15_gram218_checked

def box12133_15_gram89 : Tree 12 := .split 0 0x0 4 8 (104701788894059) box12133_15_gram90 box12133_15_gram285
private theorem box12133_15_gram89_checked : box12133_15_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram89_run box12133_15_gram89_left_eq box12133_15_gram89_right_eq box12133_15_gram90_checked box12133_15_gram285_checked

def box12133_15_gram1 : Tree 12 := .split 0 0x0 1 8 (121726370613165) box12133_15_gram2 box12133_15_gram89
private theorem box12133_15_gram1_checked : box12133_15_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram1_run box12133_15_gram1_left_eq box12133_15_gram1_right_eq box12133_15_gram2_checked box12133_15_gram89_checked

def box12133_15_gram286 : Tree 12 := .split 2 0x91a451a4 1 8 (121726370613165) box12133_15_gram287 box12133_15_gram328
private theorem box12133_15_gram286_checked : box12133_15_gram286.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram286_run box12133_15_gram286_left_eq box12133_15_gram286_right_eq box12133_15_gram287_checked box12133_15_gram328_checked

def box12133_15_gram0 : Tree 12 := .split 16 0x6120213032102130321021303210213032102130321084b9a89587b3b083b173 1 10 (119787614801520) box12133_15_gram1 box12133_15_gram286
private theorem box12133_15_gram0_checked : box12133_15_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_start = true :=
  Tree.checkToFrom_split_eq box12133_15_gram0_run box12133_15_gram0_left_eq box12133_15_gram0_right_eq box12133_15_gram1_checked box12133_15_gram286_checked

def box12133_15 : CoherenceTree 12 := .box box12133_15_gram0

theorem box12133_15_checked : box12133_15.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12133_15_gram0)
    box12133_15_start_eq box12133_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
