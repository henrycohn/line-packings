module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram218
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram252
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram276
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram298
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram316
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram335
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram341
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram353
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram368
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram377
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.box18909_14_gram384

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_14_gram27 : Tree 12 := .split 1 0x9375 5 9 (-29517250020279) box18909_14_gram28 box18909_14_gram31
private theorem box18909_14_gram27_checked : box18909_14_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram27_run box18909_14_gram27_left_eq box18909_14_gram27_right_eq box18909_14_gram28_checked box18909_14_gram31_checked

def box18909_14_gram26 : Tree 12 := .split 6 0x905191757591917575919175 1 9 (63433195479558) box18909_14_gram27 box18909_14_gram56
private theorem box18909_14_gram26_checked : box18909_14_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram26_run box18909_14_gram26_left_eq box18909_14_gram26_right_eq box18909_14_gram27_checked box18909_14_gram56_checked

def box18909_14_gram59 : Tree 12 := .split 1 0x6397 5 9 (37609214688229) box18909_14_gram60 box18909_14_gram85
private theorem box18909_14_gram59_checked : box18909_14_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram59_run box18909_14_gram59_left_eq box18909_14_gram59_right_eq box18909_14_gram60_checked box18909_14_gram85_checked

def box18909_14_gram112 : Tree 12 := .split 0 0x0 5 9 (37609214688229) box18909_14_gram113 box18909_14_gram138
private theorem box18909_14_gram112_checked : box18909_14_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram112_run box18909_14_gram112_left_eq box18909_14_gram112_right_eq box18909_14_gram113_checked box18909_14_gram138_checked

def box18909_14_gram58 : Tree 12 := .split 0 0x0 3 9 (-65418877993256) box18909_14_gram59 box18909_14_gram112
private theorem box18909_14_gram58_checked : box18909_14_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram58_run box18909_14_gram58_left_eq box18909_14_gram58_right_eq box18909_14_gram59_checked box18909_14_gram112_checked

def box18909_14_gram57 : Tree 12 := .split 0 0x0 1 9 (86138926586426) box18909_14_gram58 box18909_14_gram159
private theorem box18909_14_gram57_checked : box18909_14_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram57_run box18909_14_gram57_left_eq box18909_14_gram57_right_eq box18909_14_gram58_checked box18909_14_gram159_checked

def box18909_14_gram25 : Tree 12 := .split 0 0x0 5 9 (4045982333975) box18909_14_gram26 box18909_14_gram57
private theorem box18909_14_gram25_checked : box18909_14_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram25_run box18909_14_gram25_left_eq box18909_14_gram25_right_eq box18909_14_gram26_checked box18909_14_gram57_checked

def box18909_14_gram1 : Tree 12 := .split 25 0x6052502182302130321021533210725321303210215321303210215321303210215321303210215321303210215321303210 3 9 (-102059393727801) box18909_14_gram2 box18909_14_gram25
private theorem box18909_14_gram1_checked : box18909_14_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram1_run box18909_14_gram1_left_eq box18909_14_gram1_right_eq box18909_14_gram2_checked box18909_14_gram25_checked

def box18909_14_gram202 : Tree 12 := .split 1 0x9051 1 9 (57458644422568) box18909_14_gram203 box18909_14_gram218
private theorem box18909_14_gram202_checked : box18909_14_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram201_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram202_run box18909_14_gram202_left_eq box18909_14_gram202_right_eq box18909_14_gram203_checked box18909_14_gram218_checked

def box18909_14_gram237 : Tree 12 := .split 1 0x9051 3 9 (-96485009565134) box18909_14_gram238 box18909_14_gram243
private theorem box18909_14_gram237_checked : box18909_14_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram231_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram237_run box18909_14_gram237_left_eq box18909_14_gram237_right_eq box18909_14_gram238_checked box18909_14_gram243_checked

def box18909_14_gram231 : Tree 12 := .split 0 0x0 1 9 (57458644422568) box18909_14_gram232 box18909_14_gram237
private theorem box18909_14_gram231_checked : box18909_14_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram201_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram231_run box18909_14_gram231_left_eq box18909_14_gram231_right_eq box18909_14_gram232_checked box18909_14_gram237_checked

def box18909_14_gram201 : Tree 12 := .split 0 0x0 5 9 (102033775321981) box18909_14_gram202 box18909_14_gram231
private theorem box18909_14_gram201_checked : box18909_14_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram200_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram201_run box18909_14_gram201_left_eq box18909_14_gram201_right_eq box18909_14_gram202_checked box18909_14_gram231_checked

def box18909_14_gram200 : Tree 12 := .split 0 0x0 3 9 (-73916127129659) box18909_14_gram201 box18909_14_gram252
private theorem box18909_14_gram200_checked : box18909_14_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram199_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram200_run box18909_14_gram200_left_eq box18909_14_gram200_right_eq box18909_14_gram201_checked box18909_14_gram252_checked

def box18909_14_gram315 : Tree 12 := .split 0 0x0 1 9 (111856970156419) box18909_14_gram316 box18909_14_gram335
private theorem box18909_14_gram315_checked : box18909_14_gram315.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram297_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram315_run box18909_14_gram315_left_eq box18909_14_gram315_right_eq box18909_14_gram316_checked box18909_14_gram335_checked

def box18909_14_gram297 : Tree 12 := .split 0 0x0 5 9 (102033775321981) box18909_14_gram298 box18909_14_gram315
private theorem box18909_14_gram297_checked : box18909_14_gram297.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram275_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram297_run box18909_14_gram297_left_eq box18909_14_gram297_right_eq box18909_14_gram298_checked box18909_14_gram315_checked

def box18909_14_gram275 : Tree 12 := .split 2 0x91744251 3 9 (-73916127129659) box18909_14_gram276 box18909_14_gram297
private theorem box18909_14_gram275_checked : box18909_14_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram199_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram275_run box18909_14_gram275_left_eq box18909_14_gram275_right_eq box18909_14_gram276_checked box18909_14_gram297_checked

def box18909_14_gram199 : Tree 12 := .split 0 0x0 1 9 (86138926586426) box18909_14_gram200 box18909_14_gram275
private theorem box18909_14_gram199_checked : box18909_14_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram198_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram199_run box18909_14_gram199_left_eq box18909_14_gram199_right_eq box18909_14_gram200_checked box18909_14_gram275_checked

def box18909_14_gram367 : Tree 12 := .split 2 0x63959051 1 9 (111856970156419) box18909_14_gram368 box18909_14_gram377
private theorem box18909_14_gram367_checked : box18909_14_gram367.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram366_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram367_run box18909_14_gram367_left_eq box18909_14_gram367_right_eq box18909_14_gram368_checked box18909_14_gram377_checked

def box18909_14_gram366 : Tree 12 := .split 4 0x6152659292539532 5 9 (161016747493192) box18909_14_gram367 box18909_14_gram384
private theorem box18909_14_gram366_checked : box18909_14_gram366.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram352_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram366_run box18909_14_gram366_left_eq box18909_14_gram366_right_eq box18909_14_gram367_checked box18909_14_gram384_checked

def box18909_14_gram352 : Tree 12 := .split 4 0x917474919174a971 3 9 (-73916127129659) box18909_14_gram353 box18909_14_gram366
private theorem box18909_14_gram352_checked : box18909_14_gram352.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram340_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram352_run box18909_14_gram352_left_eq box18909_14_gram352_right_eq box18909_14_gram353_checked box18909_14_gram366_checked

def box18909_14_gram340 : Tree 12 := .split 0 0x0 1 9 (86138926586426) box18909_14_gram341 box18909_14_gram352
private theorem box18909_14_gram340_checked : box18909_14_gram340.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram198_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram340_run box18909_14_gram340_left_eq box18909_14_gram340_right_eq box18909_14_gram341_checked box18909_14_gram352_checked

def box18909_14_gram198 : Tree 12 := .split 0 0x0 5 9 (132895103601479) box18909_14_gram199 box18909_14_gram340
private theorem box18909_14_gram198_checked : box18909_14_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram172_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram198_run box18909_14_gram198_left_eq box18909_14_gram198_right_eq box18909_14_gram199_checked box18909_14_gram340_checked

def box18909_14_gram172 : Tree 12 := .split 21 0x605250218230213032102153213032102153213032102153213032102153213032102153213032102153 3 9 (-119053892000608) box18909_14_gram173 box18909_14_gram198
private theorem box18909_14_gram172_checked : box18909_14_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram172_run box18909_14_gram172_left_eq box18909_14_gram172_right_eq box18909_14_gram173_checked box18909_14_gram198_checked

def box18909_14_gram0 : Tree 12 := .split 11 0x213032102153213032102153a9719571325121303210 5 9 (71172447042483) box18909_14_gram1 box18909_14_gram172
private theorem box18909_14_gram0_checked : box18909_14_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_start = true :=
  Tree.checkToFrom_split_eq box18909_14_gram0_run box18909_14_gram0_left_eq box18909_14_gram0_right_eq box18909_14_gram1_checked box18909_14_gram172_checked

def box18909_14 : CoherenceTree 12 := .box box18909_14_gram0

theorem box18909_14_checked : box18909_14.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18909_14_gram0)
    box18909_14_start_eq box18909_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
