module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram256
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram309
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram323
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram340
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram351
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram355
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram364
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram377
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram382
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram399
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram428
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram438
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram453
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram460
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram465
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram508
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram519
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.box19941_30_gram542

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_30_gram38 : Tree 12 := .split 1 0x42b5 3 11 (-130922616308686) box19941_30_gram39 box19941_30_gram54
private theorem box19941_30_gram38_checked : box19941_30_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram38_run box19941_30_gram38_left_eq box19941_30_gram38_right_eq box19941_30_gram39_checked box19941_30_gram54_checked

def box19941_30_gram18 : Tree 12 := .split 2 0xb052b251 4 11 (52331092921398) box19941_30_gram19 box19941_30_gram38
private theorem box19941_30_gram18_checked : box19941_30_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram18_run box19941_30_gram18_left_eq box19941_30_gram18_right_eq box19941_30_gram19_checked box19941_30_gram38_checked

def box19941_30_gram80 : Tree 12 := .split 5 0x8173b073708187b381b3 1 11 (63558453405296) box19941_30_gram81 box19941_30_gram88
private theorem box19941_30_gram80_checked : box19941_30_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram80_run box19941_30_gram80_left_eq box19941_30_gram80_right_eq box19941_30_gram81_checked box19941_30_gram88_checked

def box19941_30_gram66 : Tree 12 := .split 1 0xa9b4 3 11 (-130922616308686) box19941_30_gram67 box19941_30_gram80
private theorem box19941_30_gram66_checked : box19941_30_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram65_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram66_run box19941_30_gram66_left_eq box19941_30_gram66_right_eq box19941_30_gram67_checked box19941_30_gram80_checked

def box19941_30_gram115 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (63558453405296) box19941_30_gram116 box19941_30_gram123
private theorem box19941_30_gram115_checked : box19941_30_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram103_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram115_run box19941_30_gram115_left_eq box19941_30_gram115_right_eq box19941_30_gram116_checked box19941_30_gram123_checked

def box19941_30_gram103 : Tree 12 := .split 0 0x0 3 11 (-130922616308686) box19941_30_gram104 box19941_30_gram115
private theorem box19941_30_gram103_checked : box19941_30_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram65_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram103_run box19941_30_gram103_left_eq box19941_30_gram103_right_eq box19941_30_gram104_checked box19941_30_gram115_checked

def box19941_30_gram65 : Tree 12 := .split 0 0x0 4 11 (52331092921398) box19941_30_gram66 box19941_30_gram103
private theorem box19941_30_gram65_checked : box19941_30_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram65_run box19941_30_gram65_left_eq box19941_30_gram65_right_eq box19941_30_gram66_checked box19941_30_gram103_checked

def box19941_30_gram17 : Tree 12 := .split 0 0x0 1 11 (52331092921398) box19941_30_gram18 box19941_30_gram65
private theorem box19941_30_gram17_checked : box19941_30_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram17_run box19941_30_gram17_left_eq box19941_30_gram17_right_eq box19941_30_gram18_checked box19941_30_gram65_checked

def box19941_30_gram7 : Tree 12 := .split 0 0x0 3 11 (-142149976792584) box19941_30_gram8 box19941_30_gram17
private theorem box19941_30_gram7_checked : box19941_30_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram7_run box19941_30_gram7_left_eq box19941_30_gram7_right_eq box19941_30_gram8_checked box19941_30_gram17_checked

def box19941_30_gram6 : Tree 12 := .split 0 0x0 4 11 (74785813889194) box19941_30_gram7 box19941_30_gram142
private theorem box19941_30_gram6_checked : box19941_30_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram6_run box19941_30_gram6_left_eq box19941_30_gram6_right_eq box19941_30_gram7_checked box19941_30_gram142_checked

def box19941_30_gram4 : Tree 12 := .split 0 0x0 3 11 (-164604697760380) box19941_30_gram5 box19941_30_gram6
private theorem box19941_30_gram4_checked : box19941_30_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram4_run box19941_30_gram4_left_eq box19941_30_gram4_right_eq box19941_30_gram5_checked box19941_30_gram6_checked

def box19941_30_gram3 : Tree 12 := .split 0 0x0 1 11 (74785813889194) box19941_30_gram4 box19941_30_gram169
private theorem box19941_30_gram3_checked : box19941_30_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram3_run box19941_30_gram3_left_eq box19941_30_gram3_right_eq box19941_30_gram4_checked box19941_30_gram169_checked

def box19941_30_gram2 : Tree 12 := .split 0 0x0 4 11 (119695255824787) box19941_30_gram3 box19941_30_gram198
private theorem box19941_30_gram2_checked : box19941_30_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram2_run box19941_30_gram2_left_eq box19941_30_gram2_right_eq box19941_30_gram3_checked box19941_30_gram198_checked

def box19941_30_gram218 : Tree 12 := .split 0 0x0 4 11 (74785813889194) box19941_30_gram219 box19941_30_gram256
private theorem box19941_30_gram218_checked : box19941_30_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram217_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram218_run box19941_30_gram218_left_eq box19941_30_gram218_right_eq box19941_30_gram219_checked box19941_30_gram256_checked

def box19941_30_gram217 : Tree 12 := .split 0 0x0 3 11 (-74785813889195) box19941_30_gram218 box19941_30_gram303
private theorem box19941_30_gram217_checked : box19941_30_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram216_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram217_run box19941_30_gram217_left_eq box19941_30_gram217_right_eq box19941_30_gram218_checked box19941_30_gram303_checked

def box19941_30_gram322 : Tree 12 := .split 11 0x65716120605250b16571b0736153708187b381b3b731 4 11 (63558453405296) box19941_30_gram323 box19941_30_gram340
private theorem box19941_30_gram322_checked : box19941_30_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram321_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram322_run box19941_30_gram322_left_eq box19941_30_gram322_right_eq box19941_30_gram323_checked box19941_30_gram340_checked

def box19941_30_gram321 : Tree 12 := .split 0 0x0 3 11 (-108467895340889) box19941_30_gram322 box19941_30_gram351
private theorem box19941_30_gram321_checked : box19941_30_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram320_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram321_run box19941_30_gram321_left_eq box19941_30_gram321_right_eq box19941_30_gram322_checked box19941_30_gram351_checked

def box19941_30_gram354 : Tree 12 := .split 3 0xa2b5b251b731 3 11 (-108467895340889) box19941_30_gram355 box19941_30_gram364
private theorem box19941_30_gram354_checked : box19941_30_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram320_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram354_run box19941_30_gram354_left_eq box19941_30_gram354_right_eq box19941_30_gram355_checked box19941_30_gram364_checked

def box19941_30_gram320 : Tree 12 := .split 0 0x0 1 11 (86013174373092) box19941_30_gram321 box19941_30_gram354
private theorem box19941_30_gram320_checked : box19941_30_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram308_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram320_run box19941_30_gram320_left_eq box19941_30_gram320_right_eq box19941_30_gram321_checked box19941_30_gram354_checked

def box19941_30_gram308 : Tree 12 := .split 0 0x0 4 11 (52331092921398) box19941_30_gram309 box19941_30_gram320
private theorem box19941_30_gram308_checked : box19941_30_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram307_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram308_run box19941_30_gram308_left_eq box19941_30_gram308_right_eq box19941_30_gram309_checked box19941_30_gram320_checked

def box19941_30_gram307 : Tree 12 := .split 1 0xb051 3 11 (-97240534856991) box19941_30_gram308 box19941_30_gram377
private theorem box19941_30_gram307_checked : box19941_30_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram306_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram307_run box19941_30_gram307_left_eq box19941_30_gram307_right_eq box19941_30_gram308_checked box19941_30_gram377_checked

def box19941_30_gram306 : Tree 12 := .split 0 0x0 1 11 (97240534856990) box19941_30_gram307 box19941_30_gram382
private theorem box19941_30_gram306_checked : box19941_30_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram305_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram306_run box19941_30_gram306_left_eq box19941_30_gram306_right_eq box19941_30_gram307_checked box19941_30_gram382_checked

def box19941_30_gram398 : Tree 12 := .split 1 0xb051 4 11 (97240534856990) box19941_30_gram399 box19941_30_gram428
private theorem box19941_30_gram398_checked : box19941_30_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram397_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram398_run box19941_30_gram398_left_eq box19941_30_gram398_right_eq box19941_30_gram399_checked box19941_30_gram428_checked

def box19941_30_gram437 : Tree 12 := .split 2 0xb251b051 4 11 (97240534856990) box19941_30_gram438 box19941_30_gram453
private theorem box19941_30_gram437_checked : box19941_30_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram397_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram437_run box19941_30_gram437_left_eq box19941_30_gram437_right_eq box19941_30_gram438_checked box19941_30_gram453_checked

def box19941_30_gram397 : Tree 12 := .split 0 0x0 1 11 (97240534856990) box19941_30_gram398 box19941_30_gram437
private theorem box19941_30_gram397_checked : box19941_30_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram305_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram397_run box19941_30_gram397_left_eq box19941_30_gram397_right_eq box19941_30_gram398_checked box19941_30_gram437_checked

def box19941_30_gram305 : Tree 12 := .split 0 0x0 4 11 (74785813889194) box19941_30_gram306 box19941_30_gram397
private theorem box19941_30_gram305_checked : box19941_30_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram304_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram305_run box19941_30_gram305_left_eq box19941_30_gram305_right_eq box19941_30_gram306_checked box19941_30_gram397_checked

def box19941_30_gram304 : Tree 12 := .split 1 0xb051 3 11 (-74785813889195) box19941_30_gram305 box19941_30_gram460
private theorem box19941_30_gram304_checked : box19941_30_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram304_run box19941_30_gram304_left_eq box19941_30_gram304_right_eq box19941_30_gram305_checked box19941_30_gram460_checked

def box19941_30_gram216 : Tree 12 := .split 0 0x0 1 11 (74785813889194) box19941_30_gram217 box19941_30_gram304
private theorem box19941_30_gram216_checked : box19941_30_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram216_run box19941_30_gram216_left_eq box19941_30_gram216_right_eq box19941_30_gram217_checked box19941_30_gram304_checked

def box19941_30_gram215 : Tree 12 := .split 0 0x0 4 11 (119695255824787) box19941_30_gram216 box19941_30_gram465
private theorem box19941_30_gram215_checked : box19941_30_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram215_run box19941_30_gram215_left_eq box19941_30_gram215_right_eq box19941_30_gram216_checked box19941_30_gram465_checked

def box19941_30_gram1 : Tree 12 := .split 20 0x61206052603250212130321021532130321021532130321021532130321021533210215321303210 3 11 (-119695255824787) box19941_30_gram2 box19941_30_gram215
private theorem box19941_30_gram1_checked : box19941_30_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram1_run box19941_30_gram1_left_eq box19941_30_gram1_right_eq box19941_30_gram2_checked box19941_30_gram215_checked

def box19941_30_gram507 : Tree 12 := .split 0 0x0 3 11 (-78032444626413) box19941_30_gram508 box19941_30_gram519
private theorem box19941_30_gram507_checked : box19941_30_gram507.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram506_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram507_run box19941_30_gram507_left_eq box19941_30_gram507_right_eq box19941_30_gram508_checked box19941_30_gram519_checked

def box19941_30_gram506 : Tree 12 := .split 24 0x61204210605260325021213032102153213032102153213032102153213032102153213032102153b351b25121303210 4 11 (119695255824787) box19941_30_gram507 box19941_30_gram542
private theorem box19941_30_gram506_checked : box19941_30_gram506.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram506_run box19941_30_gram506_left_eq box19941_30_gram506_right_eq box19941_30_gram507_checked box19941_30_gram542_checked

def box19941_30_gram0 : Tree 12 := .split 13 0x2130321021533210215321303210215343713251753121303210 1 11 (119695255824787) box19941_30_gram1 box19941_30_gram506
private theorem box19941_30_gram0_checked : box19941_30_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_start = true :=
  Tree.checkToFrom_split_eq box19941_30_gram0_run box19941_30_gram0_left_eq box19941_30_gram0_right_eq box19941_30_gram1_checked box19941_30_gram506_checked

def box19941_30 : CoherenceTree 12 := .box box19941_30_gram0

theorem box19941_30_checked : box19941_30.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (209329421742506, 209514139695972) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209514139695972)) (t := box19941_30_gram0)
    box19941_30_start_eq box19941_30_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
