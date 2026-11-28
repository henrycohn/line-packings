module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram225
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram236
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram284
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram297
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram312
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram313
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.box30328_10_gram328

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_10_gram44 : Tree 12 := .split 1 0x72a5 0 7 (159110724029403) box30328_10_gram45 box30328_10_gram78
private theorem box30328_10_gram44_checked : box30328_10_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram44_run box30328_10_gram44_left_eq box30328_10_gram44_right_eq box30328_10_gram45_checked box30328_10_gram78_checked

def box30328_10_gram43 : Tree 12 := .split 2 0xa0737230 5 7 (-116802910961758) box30328_10_gram44 box30328_10_gram79
private theorem box30328_10_gram43_checked : box30328_10_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram43_run box30328_10_gram43_left_eq box30328_10_gram43_right_eq box30328_10_gram44_checked box30328_10_gram79_checked

def box30328_10_gram1 : Tree 12 := .split 4 0x3120a052b0512150 0 7 (112401667432164) box30328_10_gram2 box30328_10_gram43
private theorem box30328_10_gram1_checked : box30328_10_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram1_run box30328_10_gram1_left_eq box30328_10_gram1_right_eq box30328_10_gram2_checked box30328_10_gram43_checked

def box30328_10_gram96 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (135756195730783) box30328_10_gram97 box30328_10_gram112
private theorem box30328_10_gram96_checked : box30328_10_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram96_run box30328_10_gram96_left_eq box30328_10_gram96_right_eq box30328_10_gram97_checked box30328_10_gram112_checked

def box30328_10_gram95 : Tree 12 := .split 0 0x0 5 7 (-161311345794201) box30328_10_gram96 box30328_10_gram129
private theorem box30328_10_gram95_checked : box30328_10_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram95_run box30328_10_gram95_left_eq box30328_10_gram95_right_eq box30328_10_gram96_checked box30328_10_gram129_checked

def box30328_10_gram85 : Tree 12 := .split 1 0x2150 0 7 (65692610834925) box30328_10_gram86 box30328_10_gram95
private theorem box30328_10_gram85_checked : box30328_10_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram85_run box30328_10_gram85_left_eq box30328_10_gram85_right_eq box30328_10_gram86_checked box30328_10_gram95_checked

def box30328_10_gram224 : Tree 12 := .split 2 0xb2512150 0 7 (89047139133544) box30328_10_gram225 box30328_10_gram236
private theorem box30328_10_gram224_checked : box30328_10_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram204_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram224_run box30328_10_gram224_left_eq box30328_10_gram224_right_eq box30328_10_gram225_checked box30328_10_gram236_checked

def box30328_10_gram204 : Tree 12 := .split 0 0x0 0 5 (182465252328023) box30328_10_gram205 box30328_10_gram224
private theorem box30328_10_gram204_checked : box30328_10_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram204_run box30328_10_gram204_left_eq box30328_10_gram204_right_eq box30328_10_gram205_checked box30328_10_gram224_checked

def box30328_10_gram182 : Tree 12 := .split 1 0xa073 5 7 (-161311345794201) box30328_10_gram183 box30328_10_gram204
private theorem box30328_10_gram182_checked : box30328_10_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram182_run box30328_10_gram182_left_eq box30328_10_gram182_right_eq box30328_10_gram183_checked box30328_10_gram204_checked

def box30328_10_gram150 : Tree 12 := .split 0 0x0 0 7 (65692610834925) box30328_10_gram151 box30328_10_gram182
private theorem box30328_10_gram150_checked : box30328_10_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram150_run box30328_10_gram150_left_eq box30328_10_gram150_right_eq box30328_10_gram151_checked box30328_10_gram182_checked

def box30328_10_gram84 : Tree 12 := .split 0 0x0 0 5 (159110724029403) box30328_10_gram85 box30328_10_gram150
private theorem box30328_10_gram84_checked : box30328_10_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram84_run box30328_10_gram84_left_eq box30328_10_gram84_right_eq box30328_10_gram85_checked box30328_10_gram150_checked

def box30328_10_gram83 : Tree 12 := .split 0 0x0 5 7 (-116802910961758) box30328_10_gram84 box30328_10_gram245
private theorem box30328_10_gram83_checked : box30328_10_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram83_run box30328_10_gram83_left_eq box30328_10_gram83_right_eq box30328_10_gram84_checked box30328_10_gram245_checked

def box30328_10_gram283 : Tree 12 := .split 1 0xba75 0 5 (135756195730783) box30328_10_gram284 box30328_10_gram297
private theorem box30328_10_gram283_checked : box30328_10_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram283_run box30328_10_gram283_left_eq box30328_10_gram283_right_eq box30328_10_gram284_checked box30328_10_gram297_checked

def box30328_10_gram267 : Tree 12 := .split 1 0x8073 5 7 (-161311345794201) box30328_10_gram268 box30328_10_gram283
private theorem box30328_10_gram267_checked : box30328_10_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram267_run box30328_10_gram267_left_eq box30328_10_gram267_right_eq box30328_10_gram268_checked box30328_10_gram283_checked

def box30328_10_gram266 : Tree 12 := .split 0 0x0 0 7 (159110724029403) box30328_10_gram267 box30328_10_gram312
private theorem box30328_10_gram266_checked : box30328_10_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram265_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram266_run box30328_10_gram266_left_eq box30328_10_gram266_right_eq box30328_10_gram267_checked box30328_10_gram312_checked

def box30328_10_gram265 : Tree 12 := .split 1 0x72a5 0 5 (159110724029403) box30328_10_gram266 box30328_10_gram313
private theorem box30328_10_gram265_checked : box30328_10_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram264_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram265_run box30328_10_gram265_left_eq box30328_10_gram265_right_eq box30328_10_gram266_checked box30328_10_gram313_checked

def box30328_10_gram264 : Tree 12 := .split 2 0xa0737230 5 7 (-116802910961758) box30328_10_gram265 box30328_10_gram328
private theorem box30328_10_gram264_checked : box30328_10_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram264_run box30328_10_gram264_left_eq box30328_10_gram264_right_eq box30328_10_gram265_checked box30328_10_gram328_checked

def box30328_10_gram82 : Tree 12 := .split 0 0x0 0 7 (112401667432164) box30328_10_gram83 box30328_10_gram264
private theorem box30328_10_gram82_checked : box30328_10_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram82_run box30328_10_gram82_left_eq box30328_10_gram82_right_eq box30328_10_gram83_checked box30328_10_gram264_checked

def box30328_10_gram0 : Tree 12 := .split 0 0x0 0 5 (112401667432164) box30328_10_gram1 box30328_10_gram82
private theorem box30328_10_gram0_checked : box30328_10_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_start = true :=
  Tree.checkToFrom_split_eq box30328_10_gram0_run box30328_10_gram0_left_eq box30328_10_gram0_right_eq box30328_10_gram1_checked box30328_10_gram82_checked

def box30328_10 : CoherenceTree 12 := .box box30328_10_gram0

theorem box30328_10_checked : box30328_10.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (205635062673177, 205819780626643) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 205819780626643)) (t := box30328_10_gram0)
    box30328_10_start_eq box30328_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
