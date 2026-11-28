module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram258
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram265
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram294
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram301
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram342
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram360
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram377
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram394
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram395
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.box30328_16_gram408

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_16_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (68405297885429) box30328_16_gram6 box30328_16_gram9
private theorem box30328_16_gram5_checked : box30328_16_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram5_run box30328_16_gram5_left_eq box30328_16_gram5_right_eq box30328_16_gram6_checked box30328_16_gram9_checked

def box30328_16_gram3 : Tree 12 := .split 0 0x0 0 5 (68405297885429) box30328_16_gram4 box30328_16_gram5
private theorem box30328_16_gram3_checked : box30328_16_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram3_run box30328_16_gram3_left_eq box30328_16_gram3_right_eq box30328_16_gram4_checked box30328_16_gram5_checked

def box30328_16_gram2 : Tree 12 := .split 0 0x0 5 7 (-120508546852452) box30328_16_gram3 box30328_16_gram52
private theorem box30328_16_gram2_checked : box30328_16_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram2_run box30328_16_gram2_left_eq box30328_16_gram2_right_eq box30328_16_gram3_checked box30328_16_gram52_checked

def box30328_16_gram59 : Tree 12 := .split 1 0x8073 5 7 (-163718317599947) box30328_16_gram60 box30328_16_gram75
private theorem box30328_16_gram59_checked : box30328_16_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram58_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram59_run box30328_16_gram59_left_eq box30328_16_gram59_right_eq box30328_16_gram60_checked box30328_16_gram75_checked

def box30328_16_gram58 : Tree 12 := .split 0 0x0 0 7 (160753824860104) box30328_16_gram59 box30328_16_gram90
private theorem box30328_16_gram58_checked : box30328_16_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram58_run box30328_16_gram58_left_eq box30328_16_gram58_right_eq box30328_16_gram59_checked box30328_16_gram90_checked

def box30328_16_gram56 : Tree 12 := .split 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672 0 5 (68405297885429) box30328_16_gram57 box30328_16_gram58
private theorem box30328_16_gram56_checked : box30328_16_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram56_run box30328_16_gram56_left_eq box30328_16_gram56_right_eq box30328_16_gram57_checked box30328_16_gram58_checked

def box30328_16_gram55 : Tree 12 := .split 3 0x72a0a0737230 5 7 (-120508546852452) box30328_16_gram56 box30328_16_gram91
private theorem box30328_16_gram55_checked : box30328_16_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram55_run box30328_16_gram55_left_eq box30328_16_gram55_right_eq box30328_16_gram56_checked box30328_16_gram91_checked

def box30328_16_gram1 : Tree 12 := .split 1 0xb051 0 7 (114579561372767) box30328_16_gram2 box30328_16_gram55
private theorem box30328_16_gram1_checked : box30328_16_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram1_run box30328_16_gram1_left_eq box30328_16_gram1_right_eq box30328_16_gram2_checked box30328_16_gram55_checked

def box30328_16_gram140 : Tree 12 := .split 1 0x7230 0 5 (137666693116435) box30328_16_gram141 box30328_16_gram160
private theorem box30328_16_gram140_checked : box30328_16_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram120_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram140_run box30328_16_gram140_left_eq box30328_16_gram140_right_eq box30328_16_gram141_checked box30328_16_gram160_checked

def box30328_16_gram120 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 7 (91492429629098) box30328_16_gram121 box30328_16_gram140
private theorem box30328_16_gram120_checked : box30328_16_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram120_run box30328_16_gram120_left_eq box30328_16_gram120_right_eq box30328_16_gram121_checked box30328_16_gram140_checked

def box30328_16_gram119 : Tree 12 := .split 0 0x0 5 7 (-163718317599947) box30328_16_gram120 box30328_16_gram175
private theorem box30328_16_gram119_checked : box30328_16_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram119_run box30328_16_gram119_left_eq box30328_16_gram119_right_eq box30328_16_gram120_checked box30328_16_gram175_checked

def box30328_16_gram105 : Tree 12 := .split 0 0x0 0 7 (68405297885429) box30328_16_gram106 box30328_16_gram119
private theorem box30328_16_gram105_checked : box30328_16_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram105_run box30328_16_gram105_left_eq box30328_16_gram105_right_eq box30328_16_gram106_checked box30328_16_gram119_checked

def box30328_16_gram202 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (183840956603773) box30328_16_gram203 box30328_16_gram210
private theorem box30328_16_gram202_checked : box30328_16_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram202_run box30328_16_gram202_left_eq box30328_16_gram202_right_eq box30328_16_gram203_checked box30328_16_gram210_checked

def box30328_16_gram201 : Tree 12 := .split 0 0x0 5 7 (-163718317599947) box30328_16_gram202 box30328_16_gram219
private theorem box30328_16_gram201_checked : box30328_16_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram201_run box30328_16_gram201_left_eq box30328_16_gram201_right_eq box30328_16_gram202_checked box30328_16_gram219_checked

def box30328_16_gram257 : Tree 12 := .split 0 0x0 0 7 (91492429629098) box30328_16_gram258 box30328_16_gram265
private theorem box30328_16_gram257_checked : box30328_16_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram257_run box30328_16_gram257_left_eq box30328_16_gram257_right_eq box30328_16_gram258_checked box30328_16_gram265_checked

def box30328_16_gram280 : Tree 12 := .split 1 0xa052 0 7 (91492429629098) box30328_16_gram281 box30328_16_gram294
private theorem box30328_16_gram280_checked : box30328_16_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram256_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram280_run box30328_16_gram280_left_eq box30328_16_gram280_right_eq box30328_16_gram281_checked box30328_16_gram294_checked

def box30328_16_gram256 : Tree 12 := .split 0 0x0 0 5 (183840956603773) box30328_16_gram257 box30328_16_gram280
private theorem box30328_16_gram256_checked : box30328_16_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram256_run box30328_16_gram256_left_eq box30328_16_gram256_right_eq box30328_16_gram257_checked box30328_16_gram280_checked

def box30328_16_gram238 : Tree 12 := .split 1 0xa073 5 7 (-163718317599947) box30328_16_gram239 box30328_16_gram256
private theorem box30328_16_gram238_checked : box30328_16_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram238_run box30328_16_gram238_left_eq box30328_16_gram238_right_eq box30328_16_gram239_checked box30328_16_gram256_checked

def box30328_16_gram200 : Tree 12 := .split 0 0x0 0 7 (68405297885429) box30328_16_gram201 box30328_16_gram238
private theorem box30328_16_gram200_checked : box30328_16_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram200_run box30328_16_gram200_left_eq box30328_16_gram200_right_eq box30328_16_gram201_checked box30328_16_gram238_checked

def box30328_16_gram104 : Tree 12 := .split 0 0x0 0 5 (160753824860104) box30328_16_gram105 box30328_16_gram200
private theorem box30328_16_gram104_checked : box30328_16_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram103_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram104_run box30328_16_gram104_left_eq box30328_16_gram104_right_eq box30328_16_gram105_checked box30328_16_gram200_checked

def box30328_16_gram103 : Tree 12 := .split 0 0x0 5 7 (-120508546852452) box30328_16_gram104 box30328_16_gram301
private theorem box30328_16_gram103_checked : box30328_16_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram103_run box30328_16_gram103_left_eq box30328_16_gram103_right_eq box30328_16_gram104_checked box30328_16_gram301_checked

def box30328_16_gram359 : Tree 12 := .split 1 0x65a7 0 5 (137666693116435) box30328_16_gram360 box30328_16_gram377
private theorem box30328_16_gram359_checked : box30328_16_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram341_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram359_run box30328_16_gram359_left_eq box30328_16_gram359_right_eq box30328_16_gram360_checked box30328_16_gram377_checked

def box30328_16_gram341 : Tree 12 := .split 1 0x8073 5 7 (-163718317599947) box30328_16_gram342 box30328_16_gram359
private theorem box30328_16_gram341_checked : box30328_16_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram340_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram341_run box30328_16_gram341_left_eq box30328_16_gram341_right_eq box30328_16_gram342_checked box30328_16_gram359_checked

def box30328_16_gram340 : Tree 12 := .split 0 0x0 0 7 (160753824860104) box30328_16_gram341 box30328_16_gram394
private theorem box30328_16_gram340_checked : box30328_16_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram339_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram340_run box30328_16_gram340_left_eq box30328_16_gram340_right_eq box30328_16_gram341_checked box30328_16_gram394_checked

def box30328_16_gram339 : Tree 12 := .split 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672 0 5 (160753824860104) box30328_16_gram340 box30328_16_gram395
private theorem box30328_16_gram339_checked : box30328_16_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram338_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram339_run box30328_16_gram339_left_eq box30328_16_gram339_right_eq box30328_16_gram340_checked box30328_16_gram395_checked

def box30328_16_gram338 : Tree 12 := .split 3 0x72a0a0737230 5 7 (-120508546852452) box30328_16_gram339 box30328_16_gram408
private theorem box30328_16_gram338_checked : box30328_16_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram338_run box30328_16_gram338_left_eq box30328_16_gram338_right_eq box30328_16_gram339_checked box30328_16_gram408_checked

def box30328_16_gram102 : Tree 12 := .split 0 0x0 0 7 (114579561372767) box30328_16_gram103 box30328_16_gram338
private theorem box30328_16_gram102_checked : box30328_16_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram102_run box30328_16_gram102_left_eq box30328_16_gram102_right_eq box30328_16_gram103_checked box30328_16_gram338_checked

def box30328_16_gram0 : Tree 12 := .split 1 0x6320 0 5 (114579561372767) box30328_16_gram1 box30328_16_gram102
private theorem box30328_16_gram0_checked : box30328_16_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_start = true :=
  Tree.checkToFrom_split_eq box30328_16_gram0_run box30328_16_gram0_left_eq box30328_16_gram0_right_eq box30328_16_gram1_checked box30328_16_gram102_checked

def box30328_16 : CoherenceTree 12 := .box box30328_16_gram0

theorem box30328_16_checked : box30328_16.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (206743370393976, 206928088347442) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 206928088347442)) (t := box30328_16_gram0)
    box30328_16_start_eq box30328_16_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
