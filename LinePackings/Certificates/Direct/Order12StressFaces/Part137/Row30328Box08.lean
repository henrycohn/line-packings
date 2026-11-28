module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram248
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram264
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram288
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.box30328_8_gram306

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_8_gram1 : Tree 12 := .split 3 0xa052b0512150 0 7 (111677642323810) box30328_8_gram2 box30328_8_gram45
private theorem box30328_8_gram1_checked : box30328_8_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram1_run box30328_8_gram1_left_eq box30328_8_gram1_right_eq box30328_8_gram2_checked box30328_8_gram45_checked

def box30328_8_gram94 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (135120817922785) box30328_8_gram95 box30328_8_gram108
private theorem box30328_8_gram94_checked : box30328_8_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram94_run box30328_8_gram94_left_eq box30328_8_gram94_right_eq box30328_8_gram95_checked box30328_8_gram108_checked

def box30328_8_gram93 : Tree 12 := .split 0 0x0 5 7 (-160537160604604) box30328_8_gram94 box30328_8_gram121
private theorem box30328_8_gram93_checked : box30328_8_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram93_run box30328_8_gram93_left_eq box30328_8_gram93_right_eq box30328_8_gram94_checked box30328_8_gram121_checked

def box30328_8_gram83 : Tree 12 := .split 1 0x2150 0 7 (64791291125860) box30328_8_gram84 box30328_8_gram93
private theorem box30328_8_gram83_checked : box30328_8_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram83_run box30328_8_gram83_left_eq box30328_8_gram83_right_eq box30328_8_gram84_checked box30328_8_gram93_checked

def box30328_8_gram192 : Tree 12 := .split 0 0x0 0 5 (182007169120735) box30328_8_gram193 box30328_8_gram212
private theorem box30328_8_gram192_checked : box30328_8_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram172_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram192_run box30328_8_gram192_left_eq box30328_8_gram192_right_eq box30328_8_gram193_checked box30328_8_gram212_checked

def box30328_8_gram172 : Tree 12 := .split 1 0xa073 5 7 (-160537160604604) box30328_8_gram173 box30328_8_gram192
private theorem box30328_8_gram172_checked : box30328_8_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram172_run box30328_8_gram172_left_eq box30328_8_gram172_right_eq box30328_8_gram173_checked box30328_8_gram192_checked

def box30328_8_gram142 : Tree 12 := .split 0 0x0 0 7 (64791291125860) box30328_8_gram143 box30328_8_gram172
private theorem box30328_8_gram142_checked : box30328_8_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram142_run box30328_8_gram142_left_eq box30328_8_gram142_right_eq box30328_8_gram143_checked box30328_8_gram172_checked

def box30328_8_gram82 : Tree 12 := .split 0 0x0 0 5 (158563993521760) box30328_8_gram83 box30328_8_gram142
private theorem box30328_8_gram82_checked : box30328_8_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram82_run box30328_8_gram82_left_eq box30328_8_gram82_right_eq box30328_8_gram83_checked box30328_8_gram142_checked

def box30328_8_gram81 : Tree 12 := .split 0 0x0 5 7 (-115623976489496) box30328_8_gram82 box30328_8_gram227
private theorem box30328_8_gram81_checked : box30328_8_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram81_run box30328_8_gram81_left_eq box30328_8_gram81_right_eq box30328_8_gram82_checked box30328_8_gram227_checked

def box30328_8_gram263 : Tree 12 := .split 1 0xba75 0 5 (135120817922785) box30328_8_gram264 box30328_8_gram275
private theorem box30328_8_gram263_checked : box30328_8_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram263_run box30328_8_gram263_left_eq box30328_8_gram263_right_eq box30328_8_gram264_checked box30328_8_gram275_checked

def box30328_8_gram247 : Tree 12 := .split 1 0x8073 5 7 (-160537160604604) box30328_8_gram248 box30328_8_gram263
private theorem box30328_8_gram247_checked : box30328_8_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram247_run box30328_8_gram247_left_eq box30328_8_gram247_right_eq box30328_8_gram248_checked box30328_8_gram263_checked

def box30328_8_gram246 : Tree 12 := .split 0 0x0 0 7 (158563993521760) box30328_8_gram247 box30328_8_gram288
private theorem box30328_8_gram246_checked : box30328_8_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram246_run box30328_8_gram246_left_eq box30328_8_gram246_right_eq box30328_8_gram247_checked box30328_8_gram288_checked

def box30328_8_gram245 : Tree 12 := .split 1 0x72a5 0 5 (158563993521760) box30328_8_gram246 box30328_8_gram289
private theorem box30328_8_gram245_checked : box30328_8_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram245_run box30328_8_gram245_left_eq box30328_8_gram245_right_eq box30328_8_gram246_checked box30328_8_gram289_checked

def box30328_8_gram244 : Tree 12 := .split 2 0xa0737230 5 7 (-115623976489496) box30328_8_gram245 box30328_8_gram306
private theorem box30328_8_gram244_checked : box30328_8_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram244_run box30328_8_gram244_left_eq box30328_8_gram244_right_eq box30328_8_gram245_checked box30328_8_gram306_checked

def box30328_8_gram80 : Tree 12 := .split 1 0x4051 0 7 (111677642323810) box30328_8_gram81 box30328_8_gram244
private theorem box30328_8_gram80_checked : box30328_8_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram80_run box30328_8_gram80_left_eq box30328_8_gram80_right_eq box30328_8_gram81_checked box30328_8_gram244_checked

def box30328_8_gram0 : Tree 12 := .split 1 0x6320 0 5 (111677642323810) box30328_8_gram1 box30328_8_gram80
private theorem box30328_8_gram0_checked : box30328_8_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_start = true :=
  Tree.checkToFrom_split_eq box30328_8_gram0_run box30328_8_gram0_left_eq box30328_8_gram0_right_eq box30328_8_gram1_checked box30328_8_gram80_checked

def box30328_8 : CoherenceTree 12 := .box box30328_8_gram0

theorem box30328_8_checked : box30328_8.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (205265626766245, 205450344719711) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205450344719711)) (t := box30328_8_gram0)
    box30328_8_start_eq box30328_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
