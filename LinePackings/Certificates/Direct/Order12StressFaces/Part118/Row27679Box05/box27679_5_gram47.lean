module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram15_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_5_gram47_run0 : Option (Grid 12) := box27679_5_gram47_run0Rows.map Grid.ofRows
private theorem box27679_5_gram47_run0_eq : (box27679_5_gram15_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_5_gram47_run0 := by decide +kernel

private theorem box27679_5_gram47_run : box27679_5_gram15_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_5_gram47_run0 :=
  box27679_5_gram47_run0_eq

private def box27679_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram47_run0 0 0 1 7 (-121107330360644) false).map Grid.toRows)
private def box27679_5_gram47_left : Option (Grid 12) := box27679_5_gram47_leftRows.map Grid.ofRows
private theorem box27679_5_gram47_left_eq : splitChild? row27679Orientation.signs box27679_5_gram47_run0 0 0 1 7 (-121107330360644) false = box27679_5_gram47_left := by decide +kernel

private def box27679_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram47_run0 0 0 1 7 (-121107330360644) true).map Grid.toRows)
private def box27679_5_gram47_right : Option (Grid 12) := box27679_5_gram47_rightRows.map Grid.ofRows
private theorem box27679_5_gram47_right_eq : splitChild? row27679Orientation.signs box27679_5_gram47_run0 0 0 1 7 (-121107330360644) true = box27679_5_gram47_right := by decide +kernel

private def box27679_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram47_left.bind (run row27679Orientation.signs 32 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b49097402130321075baa397b79390739740b54021303210b084a174b083a47380735073804370437031403121303210a38784732173547143718271327173417531))).map Grid.toRows)
private def box27679_5_gram48_run0 : Option (Grid 12) := box27679_5_gram48_run0Rows.map Grid.ofRows
private theorem box27679_5_gram48_run0_eq : (box27679_5_gram47_left.bind (run row27679Orientation.signs 32 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b49097402130321075baa397b79390739740b54021303210b084a174b083a47380735073804370437031403121303210a38784732173547143718271327173417531)) = box27679_5_gram48_run0 := by decide +kernel

private def box27679_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram48_run0.bind (run row27679Orientation.signs 32 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b490))).map Grid.toRows)
private def box27679_5_gram48_run32 : Option (Grid 12) := box27679_5_gram48_run32Rows.map Grid.ofRows
private theorem box27679_5_gram48_run32_eq : (box27679_5_gram48_run0.bind (run row27679Orientation.signs 32 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b490)) = box27679_5_gram48_run32 := by decide +kernel

private def box27679_5_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram48_run32.bind (run row27679Orientation.signs 32 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175ba))).map Grid.toRows)
private def box27679_5_gram48_run64 : Option (Grid 12) := box27679_5_gram48_run64Rows.map Grid.ofRows
private theorem box27679_5_gram48_run64_eq : (box27679_5_gram48_run32.bind (run row27679Orientation.signs 32 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175ba)) = box27679_5_gram48_run64 := by decide +kernel

private def box27679_5_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram48_run64.bind (run row27679Orientation.signs 1 0xb754))).map Grid.toRows)
private def box27679_5_gram48_run96 : Option (Grid 12) := box27679_5_gram48_run96Rows.map Grid.ofRows
private theorem box27679_5_gram48_run96_eq : (box27679_5_gram48_run64.bind (run row27679Orientation.signs 1 0xb754)) = box27679_5_gram48_run96 := by decide +kernel

private theorem box27679_5_gram48_run : box27679_5_gram47_left.bind (run row27679Orientation.signs 97 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b49097402130321075baa397b79390739740b54021303210b084a174b083a47380735073804370437031403121303210a38784732173547143718271327173417531) = box27679_5_gram48_run96 :=
  run_from_eq row27679Orientation.signs 32 65 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b49097402130321075baa397b79390739740b54021303210b084a174b083a47380735073804370437031403121303210a38784732173547143718271327173417531 box27679_5_gram48_run0_eq (run_from_eq row27679Orientation.signs 32 33 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b490 box27679_5_gram48_run32_eq (run_from_eq row27679Orientation.signs 32 1 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175ba box27679_5_gram48_run64_eq (box27679_5_gram48_run96_eq)))

def box27679_5_gram48 : Tree 12 := .close 97 0xb7547541b49075ba54ba54b7b5a7b7a5a475b0a4b584b084b754b054a054a0735471b49075baa4b8a3b8b5a785a7b7a5a475b584a854a354b054a0545073547175bab5a785a7b7a5a475b584a854857354715371b49075bab5a7b7a5a475b584b084857354715371b49075bab584b0845471b49085a7b08475a3b7939073a821b49097402130321075baa397b79390739740b54021303210b084a174b083a47380735073804370437031403121303210a38784732173547143718271327173417531
private theorem box27679_5_gram48_checked : box27679_5_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram48_run (by decide +kernel)

private def box27679_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram47_right.bind (run row27679Orientation.signs 2 0x54717341))).map Grid.toRows)
private def box27679_5_gram49_run0 : Option (Grid 12) := box27679_5_gram49_run0Rows.map Grid.ofRows
private theorem box27679_5_gram49_run0_eq : (box27679_5_gram47_right.bind (run row27679Orientation.signs 2 0x54717341)) = box27679_5_gram49_run0 := by decide +kernel

private theorem box27679_5_gram49_run : box27679_5_gram47_right.bind (run row27679Orientation.signs 2 0x54717341) = box27679_5_gram49_run0 :=
  box27679_5_gram49_run0_eq

private def box27679_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram49_run0 0 0 3 4 (180230124759888) false).map Grid.toRows)
private def box27679_5_gram49_left : Option (Grid 12) := box27679_5_gram49_leftRows.map Grid.ofRows
private theorem box27679_5_gram49_left_eq : splitChild? row27679Orientation.signs box27679_5_gram49_run0 0 0 3 4 (180230124759888) false = box27679_5_gram49_left := by decide +kernel

private def box27679_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram49_run0 0 0 3 4 (180230124759888) true).map Grid.toRows)
private def box27679_5_gram49_right : Option (Grid 12) := box27679_5_gram49_rightRows.map Grid.ofRows
private theorem box27679_5_gram49_right_eq : splitChild? row27679Orientation.signs box27679_5_gram49_run0 0 0 3 4 (180230124759888) true = box27679_5_gram49_right := by decide +kernel

private def box27679_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram49_left.bind (run row27679Orientation.signs 12 0xb084b49091408193b0838473984391439043804350414031))).map Grid.toRows)
private def box27679_5_gram50_run0 : Option (Grid 12) := box27679_5_gram50_run0Rows.map Grid.ofRows
private theorem box27679_5_gram50_run0_eq : (box27679_5_gram49_left.bind (run row27679Orientation.signs 12 0xb084b49091408193b0838473984391439043804350414031)) = box27679_5_gram50_run0 := by decide +kernel

private theorem box27679_5_gram50_run : box27679_5_gram49_left.bind (run row27679Orientation.signs 12 0xb084b49091408193b0838473984391439043804350414031) = box27679_5_gram50_run0 :=
  box27679_5_gram50_run0_eq

private def box27679_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram50_run0 0 0 1 7 (-110894952748348) false).map Grid.toRows)
private def box27679_5_gram50_left : Option (Grid 12) := box27679_5_gram50_leftRows.map Grid.ofRows
private theorem box27679_5_gram50_left_eq : splitChild? row27679Orientation.signs box27679_5_gram50_run0 0 0 1 7 (-110894952748348) false = box27679_5_gram50_left := by decide +kernel

private def box27679_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram50_run0 0 0 1 7 (-110894952748348) true).map Grid.toRows)
private def box27679_5_gram50_right : Option (Grid 12) := box27679_5_gram50_rightRows.map Grid.ofRows
private theorem box27679_5_gram50_right_eq : splitChild? row27679Orientation.signs box27679_5_gram50_run0 0 0 1 7 (-110894952748348) true = box27679_5_gram50_right := by decide +kernel

private def box27679_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram50_left.bind (run row27679Orientation.signs 32 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b49075ba639775637632b540a3976397b084b7932173507376325471b4903270974075bab084b793a4737031b4909740b540a387b08484735471734170417031b490))).map Grid.toRows)
private def box27679_5_gram51_run0 : Option (Grid 12) := box27679_5_gram51_run0Rows.map Grid.ofRows
private theorem box27679_5_gram51_run0_eq : (box27679_5_gram50_left.bind (run row27679Orientation.signs 32 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b49075ba639775637632b540a3976397b084b7932173507376325471b4903270974075bab084b793a4737031b4909740b540a387b08484735471734170417031b490)) = box27679_5_gram51_run0 := by decide +kernel

private def box27679_5_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram51_run0.bind (run row27679Orientation.signs 32 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b490))).map Grid.toRows)
private def box27679_5_gram51_run32 : Option (Grid 12) := box27679_5_gram51_run32Rows.map Grid.ofRows
private theorem box27679_5_gram51_run32_eq : (box27679_5_gram51_run0.bind (run row27679Orientation.signs 32 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b490)) = box27679_5_gram51_run32 := by decide +kernel

private def box27679_5_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram51_run32.bind (run row27679Orientation.signs 32 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371))).map Grid.toRows)
private def box27679_5_gram51_run64 : Option (Grid 12) := box27679_5_gram51_run64Rows.map Grid.ofRows
private theorem box27679_5_gram51_run64_eq : (box27679_5_gram51_run32.bind (run row27679Orientation.signs 32 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371)) = box27679_5_gram51_run64 := by decide +kernel

private def box27679_5_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram51_run64.bind (run row27679Orientation.signs 22 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a07390736073))).map Grid.toRows)
private def box27679_5_gram51_run96 : Option (Grid 12) := box27679_5_gram51_run96Rows.map Grid.ofRows
private theorem box27679_5_gram51_run96_eq : (box27679_5_gram51_run64.bind (run row27679Orientation.signs 22 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a07390736073)) = box27679_5_gram51_run96 := by decide +kernel

private theorem box27679_5_gram51_run : box27679_5_gram50_left.bind (run row27679Orientation.signs 118 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b49075ba639775637632b540a3976397b084b7932173507376325471b4903270974075bab084b793a4737031b4909740b540a387b08484735471734170417031b490) = box27679_5_gram51_run96 :=
  run_from_eq row27679Orientation.signs 32 86 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b49075ba639775637632b540a3976397b084b7932173507376325471b4903270974075bab084b793a4737031b4909740b540a387b08484735471734170417031b490 box27679_5_gram51_run0_eq (run_from_eq row27679Orientation.signs 32 54 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b490 box27679_5_gram51_run32_eq (run_from_eq row27679Orientation.signs 32 22 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371 box27679_5_gram51_run64_eq (box27679_5_gram51_run96_eq)))

def box27679_5_gram51 : Tree 12 := .close 118 0xa965a6737632a9b06370327095baa3b963b9a0b9b6a9b5a7b6a5a695a375a965a065b584a673a073907360735073756360727062763295715471a9b0a94075baa4b8b5a785a7639795763276b7a5a375a365a065a854a673a073607375637653607276329571a47154715371a0515031a321b54075ba6397a17585b4b58450737563765376325471537175ba639785b4b584765376325471537175ba639785b4b5847563763285715471b49075ba639775637632b540a3976397b084b7932173507376325471b4903270974075bab084b793a4737031b4909740b540a387b08484735471734170417031b490
private theorem box27679_5_gram51_checked : box27679_5_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram51_run (by decide +kernel)

private def box27679_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram50_right.bind (run row27679Orientation.signs 11 0x974076327031b4903270b08484735471734170417031))).map Grid.toRows)
private def box27679_5_gram52_run0 : Option (Grid 12) := box27679_5_gram52_run0Rows.map Grid.ofRows
private theorem box27679_5_gram52_run0_eq : (box27679_5_gram50_right.bind (run row27679Orientation.signs 11 0x974076327031b4903270b08484735471734170417031)) = box27679_5_gram52_run0 := by decide +kernel

private theorem box27679_5_gram52_run : box27679_5_gram50_right.bind (run row27679Orientation.signs 11 0x974076327031b4903270b08484735471734170417031) = box27679_5_gram52_run0 :=
  box27679_5_gram52_run0_eq

private def box27679_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram52_run0 0 0 3 4 (172929540218627) false).map Grid.toRows)
private def box27679_5_gram52_left : Option (Grid 12) := box27679_5_gram52_leftRows.map Grid.ofRows
private theorem box27679_5_gram52_left_eq : splitChild? row27679Orientation.signs box27679_5_gram52_run0 0 0 3 4 (172929540218627) false = box27679_5_gram52_left := by decide +kernel

private def box27679_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram52_run0 0 0 3 4 (172929540218627) true).map Grid.toRows)
private def box27679_5_gram52_right : Option (Grid 12) := box27679_5_gram52_rightRows.map Grid.ofRows
private theorem box27679_5_gram52_right_eq : splitChild? row27679Orientation.signs box27679_5_gram52_run0 0 0 3 4 (172929540218627) true = box27679_5_gram52_right := by decide +kernel

private def box27679_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram52_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b5845273763295718571547175ba6397b571b790b490b190927075bab08475637632b7819741b790b490b190327097409140b184b084b19381939843b54391439043804370414031))).map Grid.toRows)
private def box27679_5_gram53_run0 : Option (Grid 12) := box27679_5_gram53_run0Rows.map Grid.ofRows
private theorem box27679_5_gram53_run0_eq : (box27679_5_gram52_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b5845273763295718571547175ba6397b571b790b490b190927075bab08475637632b7819741b790b490b190327097409140b184b084b19381939843b54391439043804370414031)) = box27679_5_gram53_run0 := by decide +kernel

private def box27679_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram53_run0.bind (run row27679Orientation.signs 10 0x7352537175bab5a775965296b584527376329571))).map Grid.toRows)
private def box27679_5_gram53_run32 : Option (Grid 12) := box27679_5_gram53_run32Rows.map Grid.ofRows
private theorem box27679_5_gram53_run32_eq : (box27679_5_gram53_run0.bind (run row27679Orientation.signs 10 0x7352537175bab5a775965296b584527376329571)) = box27679_5_gram53_run32 := by decide +kernel

private theorem box27679_5_gram53_run : box27679_5_gram52_left.bind (run row27679Orientation.signs 42 0x7352537175bab5a775965296b5845273763295718571547175ba6397b571b790b490b190927075bab08475637632b7819741b790b490b190327097409140b184b084b19381939843b54391439043804370414031) = box27679_5_gram53_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x7352537175bab5a775965296b5845273763295718571547175ba6397b571b790b490b190927075bab08475637632b7819741b790b490b190327097409140b184b084b19381939843b54391439043804370414031 box27679_5_gram53_run0_eq (box27679_5_gram53_run32_eq)

def box27679_5_gram53 : Tree 12 := .close 42 0x7352537175bab5a775965296b5845273763295718571547175ba6397b571b790b490b190927075bab08475637632b7819741b790b490b190327097409140b184b084b19381939843b54391439043804370414031
private theorem box27679_5_gram53_checked : box27679_5_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram53_run (by decide +kernel)

private def box27679_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram52_right.bind (run row27679Orientation.signs 32 0x9765756376329571537197413270974075ba639775637632b5717031b790b1903270b740974075bab584b084b7938593b193847375639843914390438043734170414031))).map Grid.toRows)
private def box27679_5_gram54_run0 : Option (Grid 12) := box27679_5_gram54_run0Rows.map Grid.ofRows
private theorem box27679_5_gram54_run0_eq : (box27679_5_gram52_right.bind (run row27679Orientation.signs 32 0x9765756376329571537197413270974075ba639775637632b5717031b790b1903270b740974075bab584b084b7938593b193847375639843914390438043734170414031)) = box27679_5_gram54_run0 := by decide +kernel

private def box27679_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram54_run0.bind (run row27679Orientation.signs 2 0x97657563))).map Grid.toRows)
private def box27679_5_gram54_run32 : Option (Grid 12) := box27679_5_gram54_run32Rows.map Grid.ofRows
private theorem box27679_5_gram54_run32_eq : (box27679_5_gram54_run0.bind (run row27679Orientation.signs 2 0x97657563)) = box27679_5_gram54_run32 := by decide +kernel

private theorem box27679_5_gram54_run : box27679_5_gram52_right.bind (run row27679Orientation.signs 34 0x9765756376329571537197413270974075ba639775637632b5717031b790b1903270b740974075bab584b084b7938593b193847375639843914390438043734170414031) = box27679_5_gram54_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x9765756376329571537197413270974075ba639775637632b5717031b790b1903270b740974075bab584b084b7938593b193847375639843914390438043734170414031 box27679_5_gram54_run0_eq (box27679_5_gram54_run32_eq)

def box27679_5_gram54 : Tree 12 := .close 34 0x9765756376329571537197413270974075ba639775637632b5717031b790b1903270b740974075bab584b084b7938593b193847375639843914390438043734170414031
private theorem box27679_5_gram54_checked : box27679_5_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram54_run (by decide +kernel)

def box27679_5_gram52 : Tree 12 := .split 11 0x974076327031b4903270b08484735471734170417031 3 4 (172929540218627) box27679_5_gram53 box27679_5_gram54
private theorem box27679_5_gram52_checked : box27679_5_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram52_run box27679_5_gram52_left_eq box27679_5_gram52_right_eq box27679_5_gram53_checked box27679_5_gram54_checked

def box27679_5_gram50 : Tree 12 := .split 12 0xb084b49091408193b0838473984391439043804350414031 1 7 (-110894952748348) box27679_5_gram51 box27679_5_gram52
private theorem box27679_5_gram50_checked : box27679_5_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram50_run box27679_5_gram50_left_eq box27679_5_gram50_right_eq box27679_5_gram51_checked box27679_5_gram52_checked

private def box27679_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram49_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_5_gram55_run0 : Option (Grid 12) := box27679_5_gram55_run0Rows.map Grid.ofRows
private theorem box27679_5_gram55_run0_eq : (box27679_5_gram49_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_5_gram55_run0 := by decide +kernel

private theorem box27679_5_gram55_run : box27679_5_gram49_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_5_gram55_run0 :=
  box27679_5_gram55_run0_eq

def box27679_5_gram55 : Tree 12 := .close 1 0x7043
private theorem box27679_5_gram55_checked : box27679_5_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram55_run (by decide +kernel)

def box27679_5_gram49 : Tree 12 := .split 2 0x54717341 3 4 (180230124759888) box27679_5_gram50 box27679_5_gram55
private theorem box27679_5_gram49_checked : box27679_5_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram47_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram49_run box27679_5_gram49_left_eq box27679_5_gram49_right_eq box27679_5_gram50_checked box27679_5_gram55_checked

def box27679_5_gram47 : Tree 12 := .split 1 0xb384 1 7 (-121107330360644) box27679_5_gram48 box27679_5_gram49
theorem box27679_5_gram47_checked : box27679_5_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram47_run box27679_5_gram47_left_eq box27679_5_gram47_right_eq box27679_5_gram48_checked box27679_5_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
