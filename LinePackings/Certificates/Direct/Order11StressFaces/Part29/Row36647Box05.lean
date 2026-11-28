module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram6
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram13
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram38
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram48
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram87
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram95
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram132
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram155
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram178
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram203
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram233
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram254
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram275
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram290
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram311
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram341
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram349
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram370
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram385
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram391
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram412
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram422
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram443
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram448
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram463
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.box36647_5_gram478

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_5_gram5 : Tree 11 := .split 7 0x21a66194915442a6a49686949564 5 6 (43582074770383) box36647_5_gram6 box36647_5_gram13
private theorem box36647_5_gram5_checked : box36647_5_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram5_run box36647_5_gram5_left_eq box36647_5_gram5_right_eq box36647_5_gram6_checked box36647_5_gram13_checked

def box36647_5_gram4 : Tree 11 := .split 0 0x0 4 6 (-145725307807677) box36647_5_gram5 box36647_5_gram38
private theorem box36647_5_gram4_checked : box36647_5_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram4_run box36647_5_gram4_left_eq box36647_5_gram4_right_eq box36647_5_gram5_checked box36647_5_gram38_checked

def box36647_5_gram47 : Tree 11 := .split 0 0x0 4 6 (-145725307807677) box36647_5_gram48 box36647_5_gram87
private theorem box36647_5_gram47_checked : box36647_5_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram47_run box36647_5_gram47_left_eq box36647_5_gram47_right_eq box36647_5_gram48_checked box36647_5_gram87_checked

def box36647_5_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (43582074770383) box36647_5_gram4 box36647_5_gram47
private theorem box36647_5_gram3_checked : box36647_5_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram3_run box36647_5_gram3_left_eq box36647_5_gram3_right_eq box36647_5_gram4_checked box36647_5_gram47_checked

def box36647_5_gram131 : Tree 11 := .split 5 0x90419154a45140515041 4 6 (-171261116067001) box36647_5_gram132 box36647_5_gram155
private theorem box36647_5_gram131_checked : box36647_5_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram130_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram131_run box36647_5_gram131_left_eq box36647_5_gram131_right_eq box36647_5_gram132_checked box36647_5_gram155_checked

def box36647_5_gram130 : Tree 11 := .split 7 0x5062605250626052927650627652 4 5 (18046266511059) box36647_5_gram131 box36647_5_gram178
private theorem box36647_5_gram130_checked : box36647_5_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram94_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram130_run box36647_5_gram130_left_eq box36647_5_gram130_right_eq box36647_5_gram131_checked box36647_5_gram178_checked

def box36647_5_gram94 : Tree 11 := .split 2 0xa4968694 5 6 (145725307807677) box36647_5_gram95 box36647_5_gram130
private theorem box36647_5_gram94_checked : box36647_5_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram93_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram94_run box36647_5_gram94_left_eq box36647_5_gram94_right_eq box36647_5_gram95_checked box36647_5_gram130_checked

def box36647_5_gram93 : Tree 11 := .split 0 0x0 4 6 (-145725307807677) box36647_5_gram94 box36647_5_gram203
private theorem box36647_5_gram93_checked : box36647_5_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram92_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram93_run box36647_5_gram93_left_eq box36647_5_gram93_right_eq box36647_5_gram94_checked box36647_5_gram203_checked

def box36647_5_gram232 : Tree 11 := .split 0 0x0 4 5 (69117883029706) box36647_5_gram233 box36647_5_gram254
private theorem box36647_5_gram232_checked : box36647_5_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram231_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram232_run box36647_5_gram232_left_eq box36647_5_gram232_right_eq box36647_5_gram233_checked box36647_5_gram254_checked

def box36647_5_gram231 : Tree 11 := .split 1 0xa496 5 6 (145725307807677) box36647_5_gram232 box36647_5_gram275
private theorem box36647_5_gram231_checked : box36647_5_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram230_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram231_run box36647_5_gram231_left_eq box36647_5_gram231_right_eq box36647_5_gram232_checked box36647_5_gram275_checked

def box36647_5_gram230 : Tree 11 := .split 0 0x0 4 6 (-145725307807677) box36647_5_gram231 box36647_5_gram290
private theorem box36647_5_gram230_checked : box36647_5_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram92_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram230_run box36647_5_gram230_left_eq box36647_5_gram230_right_eq box36647_5_gram231_checked box36647_5_gram290_checked

def box36647_5_gram92 : Tree 11 := .split 0 0x0 4 5 (43582074770383) box36647_5_gram93 box36647_5_gram230
private theorem box36647_5_gram92_checked : box36647_5_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram92_run box36647_5_gram92_left_eq box36647_5_gram92_right_eq box36647_5_gram93_checked box36647_5_gram230_checked

def box36647_5_gram2 : Tree 11 := .split 0 0x0 5 6 (94653691289030) box36647_5_gram3 box36647_5_gram92
private theorem box36647_5_gram2_checked : box36647_5_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram2_run box36647_5_gram2_left_eq box36647_5_gram2_right_eq box36647_5_gram3_checked box36647_5_gram92_checked

def box36647_5_gram1 : Tree 11 := .split 0 0x0 4 6 (-94653691289030) box36647_5_gram2 box36647_5_gram311
private theorem box36647_5_gram1_checked : box36647_5_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram1_run box36647_5_gram1_left_eq box36647_5_gram1_right_eq box36647_5_gram2_checked box36647_5_gram311_checked

def box36647_5_gram348 : Tree 11 := .split 1 0xa265 4 5 (120189499548353) box36647_5_gram349 box36647_5_gram370
private theorem box36647_5_gram348_checked : box36647_5_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram340_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram348_run box36647_5_gram348_left_eq box36647_5_gram348_right_eq box36647_5_gram349_checked box36647_5_gram370_checked

def box36647_5_gram340 : Tree 11 := .split 2 0xa4968694 5 6 (43582074770383) box36647_5_gram341 box36647_5_gram348
private theorem box36647_5_gram340_checked : box36647_5_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram339_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram340_run box36647_5_gram340_left_eq box36647_5_gram340_right_eq box36647_5_gram341_checked box36647_5_gram348_checked

def box36647_5_gram339 : Tree 11 := .split 1 0x9154 4 6 (-145725307807677) box36647_5_gram340 box36647_5_gram385
private theorem box36647_5_gram339_checked : box36647_5_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram338_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram339_run box36647_5_gram339_left_eq box36647_5_gram339_right_eq box36647_5_gram340_checked box36647_5_gram385_checked

def box36647_5_gram390 : Tree 11 := .split 12 0x954121509154715495415041745140515041a45140515041 4 6 (-145725307807677) box36647_5_gram391 box36647_5_gram412
private theorem box36647_5_gram390_checked : box36647_5_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram338_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram390_run box36647_5_gram390_left_eq box36647_5_gram390_right_eq box36647_5_gram391_checked box36647_5_gram412_checked

def box36647_5_gram338 : Tree 11 := .split 1 0x61a5 4 5 (145725307807677) box36647_5_gram339 box36647_5_gram390
private theorem box36647_5_gram338_checked : box36647_5_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram337_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram338_run box36647_5_gram338_left_eq box36647_5_gram338_right_eq box36647_5_gram339_checked box36647_5_gram390_checked

def box36647_5_gram421 : Tree 11 := .split 1 0xa496 5 6 (145725307807677) box36647_5_gram422 box36647_5_gram443
private theorem box36647_5_gram421_checked : box36647_5_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram420_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram421_run box36647_5_gram421_left_eq box36647_5_gram421_right_eq box36647_5_gram422_checked box36647_5_gram443_checked

def box36647_5_gram420 : Tree 11 := .split 0 0x0 4 6 (-145725307807677) box36647_5_gram421 box36647_5_gram448
private theorem box36647_5_gram420_checked : box36647_5_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram419_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram420_run box36647_5_gram420_left_eq box36647_5_gram420_right_eq box36647_5_gram421_checked box36647_5_gram448_checked

def box36647_5_gram419 : Tree 11 := .split 2 0x92767652 4 5 (145725307807677) box36647_5_gram420 box36647_5_gram463
private theorem box36647_5_gram419_checked : box36647_5_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram337_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram419_run box36647_5_gram419_left_eq box36647_5_gram419_right_eq box36647_5_gram420_checked box36647_5_gram463_checked

def box36647_5_gram337 : Tree 11 := .split 0 0x0 5 6 (94653691289030) box36647_5_gram338 box36647_5_gram419
private theorem box36647_5_gram337_checked : box36647_5_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram336_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram337_run box36647_5_gram337_left_eq box36647_5_gram337_right_eq box36647_5_gram338_checked box36647_5_gram419_checked

def box36647_5_gram336 : Tree 11 := .split 1 0xa451 4 6 (-94653691289030) box36647_5_gram337 box36647_5_gram478
private theorem box36647_5_gram336_checked : box36647_5_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram336_run box36647_5_gram336_left_eq box36647_5_gram336_right_eq box36647_5_gram337_checked box36647_5_gram478_checked

def box36647_5_gram0 : Tree 11 := .split 2 0x92763270 4 5 (94653691289030) box36647_5_gram1 box36647_5_gram336
private theorem box36647_5_gram0_checked : box36647_5_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_start = true :=
  Tree.checkToFrom_split_eq box36647_5_gram0_run box36647_5_gram0_left_eq box36647_5_gram0_right_eq box36647_5_gram1_checked box36647_5_gram336_checked

def box36647_5 : CoherenceTree 11 := .box box36647_5_gram0

theorem box36647_5_checked : box36647_5.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box36647_5_gram0)
    box36647_5_start_eq box36647_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
