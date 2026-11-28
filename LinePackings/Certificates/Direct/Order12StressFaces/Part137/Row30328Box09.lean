module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram226
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram256
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram272
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram283
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram298
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram299
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.box30328_9_gram314

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_9_gram1 : Tree 12 := .split 3 0xa052b0512150 0 7 (112039533656830) box30328_9_gram2 box30328_9_gram45
private theorem box30328_9_gram1_checked : box30328_9_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram1_run box30328_9_gram1_left_eq box30328_9_gram1_right_eq box30328_9_gram2_checked box30328_9_gram45_checked

def box30328_9_gram96 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (135438415910916) box30328_9_gram97 box30328_9_gram112
private theorem box30328_9_gram96_checked : box30328_9_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram96_run box30328_9_gram96_left_eq box30328_9_gram96_right_eq box30328_9_gram97_checked box30328_9_gram112_checked

def box30328_9_gram95 : Tree 12 := .split 0 0x0 5 7 (-160922520053314) box30328_9_gram96 box30328_9_gram127
private theorem box30328_9_gram95_checked : box30328_9_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram95_run box30328_9_gram95_left_eq box30328_9_gram95_right_eq box30328_9_gram96_checked box30328_9_gram127_checked

def box30328_9_gram85 : Tree 12 := .split 1 0x2150 0 7 (65241769148657) box30328_9_gram86 box30328_9_gram95
private theorem box30328_9_gram85_checked : box30328_9_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram85_run box30328_9_gram85_left_eq box30328_9_gram85_right_eq box30328_9_gram86_checked box30328_9_gram95_checked

def box30328_9_gram218 : Tree 12 := .split 2 0xb2512150 0 7 (88640651402743) box30328_9_gram219 box30328_9_gram226
private theorem box30328_9_gram218_checked : box30328_9_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram218_run box30328_9_gram218_left_eq box30328_9_gram218_right_eq box30328_9_gram219_checked box30328_9_gram226_checked

def box30328_9_gram198 : Tree 12 := .split 0 0x0 0 5 (182236180419090) box30328_9_gram199 box30328_9_gram218
private theorem box30328_9_gram198_checked : box30328_9_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram178_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram198_run box30328_9_gram198_left_eq box30328_9_gram198_right_eq box30328_9_gram199_checked box30328_9_gram218_checked

def box30328_9_gram178 : Tree 12 := .split 1 0xa073 5 7 (-160922520053314) box30328_9_gram179 box30328_9_gram198
private theorem box30328_9_gram178_checked : box30328_9_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram148_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram178_run box30328_9_gram178_left_eq box30328_9_gram178_right_eq box30328_9_gram179_checked box30328_9_gram198_checked

def box30328_9_gram148 : Tree 12 := .split 0 0x0 0 7 (65241769148657) box30328_9_gram149 box30328_9_gram178
private theorem box30328_9_gram148_checked : box30328_9_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram148_run box30328_9_gram148_left_eq box30328_9_gram148_right_eq box30328_9_gram149_checked box30328_9_gram178_checked

def box30328_9_gram84 : Tree 12 := .split 0 0x0 0 5 (158837298165003) box30328_9_gram85 box30328_9_gram148
private theorem box30328_9_gram84_checked : box30328_9_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram84_run box30328_9_gram84_left_eq box30328_9_gram84_right_eq box30328_9_gram85_checked box30328_9_gram148_checked

def box30328_9_gram83 : Tree 12 := .split 0 0x0 5 7 (-116209977433450) box30328_9_gram84 box30328_9_gram233
private theorem box30328_9_gram83_checked : box30328_9_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram83_run box30328_9_gram83_left_eq box30328_9_gram83_right_eq box30328_9_gram84_checked box30328_9_gram233_checked

def box30328_9_gram271 : Tree 12 := .split 1 0xba75 0 5 (135438415910916) box30328_9_gram272 box30328_9_gram283
private theorem box30328_9_gram271_checked : box30328_9_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram271_run box30328_9_gram271_left_eq box30328_9_gram271_right_eq box30328_9_gram272_checked box30328_9_gram283_checked

def box30328_9_gram255 : Tree 12 := .split 1 0x8073 5 7 (-160922520053314) box30328_9_gram256 box30328_9_gram271
private theorem box30328_9_gram255_checked : box30328_9_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram255_run box30328_9_gram255_left_eq box30328_9_gram255_right_eq box30328_9_gram256_checked box30328_9_gram271_checked

def box30328_9_gram254 : Tree 12 := .split 0 0x0 0 7 (158837298165003) box30328_9_gram255 box30328_9_gram298
private theorem box30328_9_gram254_checked : box30328_9_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram253_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram254_run box30328_9_gram254_left_eq box30328_9_gram254_right_eq box30328_9_gram255_checked box30328_9_gram298_checked

def box30328_9_gram253 : Tree 12 := .split 1 0x72a5 0 5 (158837298165003) box30328_9_gram254 box30328_9_gram299
private theorem box30328_9_gram253_checked : box30328_9_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram252_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram253_run box30328_9_gram253_left_eq box30328_9_gram253_right_eq box30328_9_gram254_checked box30328_9_gram299_checked

def box30328_9_gram252 : Tree 12 := .split 2 0xa0737230 5 7 (-116209977433450) box30328_9_gram253 box30328_9_gram314
private theorem box30328_9_gram252_checked : box30328_9_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram252_run box30328_9_gram252_left_eq box30328_9_gram252_right_eq box30328_9_gram253_checked box30328_9_gram314_checked

def box30328_9_gram82 : Tree 12 := .split 1 0x4051 0 7 (112039533656830) box30328_9_gram83 box30328_9_gram252
private theorem box30328_9_gram82_checked : box30328_9_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram82_run box30328_9_gram82_left_eq box30328_9_gram82_right_eq box30328_9_gram83_checked box30328_9_gram252_checked

def box30328_9_gram0 : Tree 12 := .split 0 0x0 0 5 (112039533656830) box30328_9_gram1 box30328_9_gram82
private theorem box30328_9_gram0_checked : box30328_9_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_start = true :=
  Tree.checkToFrom_split_eq box30328_9_gram0_run box30328_9_gram0_left_eq box30328_9_gram0_right_eq box30328_9_gram1_checked box30328_9_gram82_checked

def box30328_9 : CoherenceTree 12 := .box box30328_9_gram0

theorem box30328_9_checked : box30328_9.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (205450344719711, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (205450344719711, 205635062673177)) (t := box30328_9_gram0)
    box30328_9_start_eq box30328_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
