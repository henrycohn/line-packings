module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram719_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_15_gram741_run0 : Option (Grid 12) := box27686_15_gram741_run0Rows.map Grid.ofRows
private theorem box27686_15_gram741_run0_eq : (box27686_15_gram719_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_15_gram741_run0 := by decide +kernel

private theorem box27686_15_gram741_run : box27686_15_gram719_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_15_gram741_run0 :=
  box27686_15_gram741_run0_eq

private def box27686_15_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram741_run0 0 0 1 7 (-44820424855727) false).map Grid.toRows)
private def box27686_15_gram741_left : Option (Grid 12) := box27686_15_gram741_leftRows.map Grid.ofRows
private theorem box27686_15_gram741_left_eq : splitChild? row27686Orientation.signs box27686_15_gram741_run0 0 0 1 7 (-44820424855727) false = box27686_15_gram741_left := by decide +kernel

private def box27686_15_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram741_run0 0 0 1 7 (-44820424855727) true).map Grid.toRows)
private def box27686_15_gram741_right : Option (Grid 12) := box27686_15_gram741_rightRows.map Grid.ofRows
private theorem box27686_15_gram741_right_eq : splitChild? row27686Orientation.signs box27686_15_gram741_run0 0 0 1 7 (-44820424855727) true = box27686_15_gram741_right := by decide +kernel

private def box27686_15_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram741_left.bind (run row27686Orientation.signs 15 0xa87187317184817487a184a1a4818490983084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_15_gram742_run0 : Option (Grid 12) := box27686_15_gram742_run0Rows.map Grid.ofRows
private theorem box27686_15_gram742_run0_eq : (box27686_15_gram741_left.bind (run row27686Orientation.signs 15 0xa87187317184817487a184a1a4818490983084a78173807387a1a4717031)) = box27686_15_gram742_run0 := by decide +kernel

private theorem box27686_15_gram742_run : box27686_15_gram741_left.bind (run row27686Orientation.signs 15 0xa87187317184817487a184a1a4818490983084a78173807387a1a4717031) = box27686_15_gram742_run0 :=
  box27686_15_gram742_run0_eq

def box27686_15_gram742 : Tree 12 := .close 15 0xa87187317184817487a184a1a4818490983084a78173807387a1a4717031
private theorem box27686_15_gram742_checked : box27686_15_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram741_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram742_run (by decide +kernel)

private theorem box27686_15_gram743_run : box27686_15_gram741_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram741_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram741_right

private def box27686_15_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram741_right 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram743_left : Option (Grid 12) := box27686_15_gram743_leftRows.map Grid.ofRows
private theorem box27686_15_gram743_left_eq : splitChild? row27686Orientation.signs box27686_15_gram741_right 0 0 1 10 (44820424855727) false = box27686_15_gram743_left := by decide +kernel

private def box27686_15_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram741_right 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram743_right : Option (Grid 12) := box27686_15_gram743_rightRows.map Grid.ofRows
private theorem box27686_15_gram743_right_eq : splitChild? row27686Orientation.signs box27686_15_gram741_right 0 0 1 10 (44820424855727) true = box27686_15_gram743_right := by decide +kernel

private def box27686_15_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram743_left.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_15_gram744_run0 : Option (Grid 12) := box27686_15_gram744_run0Rows.map Grid.ofRows
private theorem box27686_15_gram744_run0_eq : (box27686_15_gram743_left.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_15_gram744_run0 := by decide +kernel

private theorem box27686_15_gram744_run : box27686_15_gram743_left.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_15_gram744_run0 :=
  box27686_15_gram744_run0_eq

private def box27686_15_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram744_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram744_left : Option (Grid 12) := box27686_15_gram744_leftRows.map Grid.ofRows
private theorem box27686_15_gram744_left_eq : splitChild? row27686Orientation.signs box27686_15_gram744_run0 0 0 3 7 (99178382928233) false = box27686_15_gram744_left := by decide +kernel

private def box27686_15_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram744_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram744_right : Option (Grid 12) := box27686_15_gram744_rightRows.map Grid.ofRows
private theorem box27686_15_gram744_right_eq : splitChild? row27686Orientation.signs box27686_15_gram744_run0 0 0 3 7 (99178382928233) true = box27686_15_gram744_right := by decide +kernel

private def box27686_15_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram744_left.bind (run row27686Orientation.signs 13 0x63729183847381737653637287a1918032709830817380737031))).map Grid.toRows)
private def box27686_15_gram745_run0 : Option (Grid 12) := box27686_15_gram745_run0Rows.map Grid.ofRows
private theorem box27686_15_gram745_run0_eq : (box27686_15_gram744_left.bind (run row27686Orientation.signs 13 0x63729183847381737653637287a1918032709830817380737031)) = box27686_15_gram745_run0 := by decide +kernel

private theorem box27686_15_gram745_run : box27686_15_gram744_left.bind (run row27686Orientation.signs 13 0x63729183847381737653637287a1918032709830817380737031) = box27686_15_gram745_run0 :=
  box27686_15_gram745_run0_eq

private def box27686_15_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram745_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram745_left : Option (Grid 12) := box27686_15_gram745_leftRows.map Grid.ofRows
private theorem box27686_15_gram745_left_eq : splitChild? row27686Orientation.signs box27686_15_gram745_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram745_left := by decide +kernel

private def box27686_15_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram745_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram745_right : Option (Grid 12) := box27686_15_gram745_rightRows.map Grid.ofRows
private theorem box27686_15_gram745_right_eq : splitChild? row27686Orientation.signs box27686_15_gram745_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram745_right := by decide +kernel

private def box27686_15_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram745_left.bind (run row27686Orientation.signs 9 0x987197417194917497839183817398719741))).map Grid.toRows)
private def box27686_15_gram746_run0 : Option (Grid 12) := box27686_15_gram746_run0Rows.map Grid.ofRows
private theorem box27686_15_gram746_run0_eq : (box27686_15_gram745_left.bind (run row27686Orientation.signs 9 0x987197417194917497839183817398719741)) = box27686_15_gram746_run0 := by decide +kernel

private theorem box27686_15_gram746_run : box27686_15_gram745_left.bind (run row27686Orientation.signs 9 0x987197417194917497839183817398719741) = box27686_15_gram746_run0 :=
  box27686_15_gram746_run0_eq

def box27686_15_gram746 : Tree 12 := .close 9 0x987197417194917497839183817398719741
private theorem box27686_15_gram746_checked : box27686_15_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram745_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram746_run (by decide +kernel)

private def box27686_15_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram745_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b285b253827185418490218082b6b58652868073b2538541903184908640b586528664a591838573827352738173a653408185419831849063708640b3a8608764a5a653765387a184a1408154715371849063703270817380737653607287a175a184a14081a471a3715371754170318490))).map Grid.toRows)
private def box27686_15_gram747_run0 : Option (Grid 12) := box27686_15_gram747_run0Rows.map Grid.ofRows
private theorem box27686_15_gram747_run0_eq : (box27686_15_gram745_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b285b253827185418490218082b6b58652868073b2538541903184908640b586528664a591838573827352738173a653408185419831849063708640b3a8608764a5a653765387a184a1408154715371849063703270817380737653607287a175a184a14081a471a3715371754170318490)) = box27686_15_gram747_run0 := by decide +kernel

private def box27686_15_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram747_run0.bind (run row27686Orientation.signs 29 0x32103287218782b6b285b253827185418490218082b6b58652868073b2538541903184908640b586528664a591838573827352738173a6534081))).map Grid.toRows)
private def box27686_15_gram747_run32 : Option (Grid 12) := box27686_15_gram747_run32Rows.map Grid.ofRows
private theorem box27686_15_gram747_run32_eq : (box27686_15_gram747_run0.bind (run row27686Orientation.signs 29 0x32103287218782b6b285b253827185418490218082b6b58652868073b2538541903184908640b586528664a591838573827352738173a6534081)) = box27686_15_gram747_run32 := by decide +kernel

private theorem box27686_15_gram747_run : box27686_15_gram745_right.bind (run row27686Orientation.signs 61 0x32103287218782b6b285b253827185418490218082b6b58652868073b2538541903184908640b586528664a591838573827352738173a653408185419831849063708640b3a8608764a5a653765387a184a1408154715371849063703270817380737653607287a175a184a14081a471a3715371754170318490) = box27686_15_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x32103287218782b6b285b253827185418490218082b6b58652868073b2538541903184908640b586528664a591838573827352738173a653408185419831849063708640b3a8608764a5a653765387a184a1408154715371849063703270817380737653607287a175a184a14081a471a3715371754170318490 box27686_15_gram747_run0_eq (box27686_15_gram747_run32_eq)

def box27686_15_gram747 : Tree 12 := .close 61 0x32103287218782b6b285b253827185418490218082b6b58652868073b2538541903184908640b586528664a591838573827352738173a653408185419831849063708640b3a8608764a5a653765387a184a1408154715371849063703270817380737653607287a175a184a14081a471a3715371754170318490
private theorem box27686_15_gram747_checked : box27686_15_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram745_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram747_run (by decide +kernel)

def box27686_15_gram745 : Tree 12 := .split 13 0x63729183847381737653637287a1918032709830817380737031 1 7 (-33254500174424) box27686_15_gram746 box27686_15_gram747
private theorem box27686_15_gram745_checked : box27686_15_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram744_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram745_run box27686_15_gram745_left_eq box27686_15_gram745_right_eq box27686_15_gram746_checked box27686_15_gram747_checked

private def box27686_15_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram744_right.bind (run row27686Orientation.signs 32 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081983190318031849063709183817376536372607287a184a170813270b783b08381737653637287a1708191803270847381738073765363729871a37197317031))).map Grid.toRows)
private def box27686_15_gram748_run0 : Option (Grid 12) := box27686_15_gram748_run0Rows.map Grid.ofRows
private theorem box27686_15_gram748_run0_eq : (box27686_15_gram744_right.bind (run row27686Orientation.signs 32 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081983190318031849063709183817376536372607287a184a170813270b783b08381737653637287a1708191803270847381738073765363729871a37197317031)) = box27686_15_gram748_run0 := by decide +kernel

private def box27686_15_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram748_run0.bind (run row27686Orientation.signs 32 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081))).map Grid.toRows)
private def box27686_15_gram748_run32 : Option (Grid 12) := box27686_15_gram748_run32Rows.map Grid.ofRows
private theorem box27686_15_gram748_run32_eq : (box27686_15_gram748_run0.bind (run row27686Orientation.signs 32 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081)) = box27686_15_gram748_run32 := by decide +kernel

private def box27686_15_gram748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram748_run32.bind (run row27686Orientation.signs 9 0x63b996b860877632864063b996b864a5a653))).map Grid.toRows)
private def box27686_15_gram748_run64 : Option (Grid 12) := box27686_15_gram748_run64Rows.map Grid.ofRows
private theorem box27686_15_gram748_run64_eq : (box27686_15_gram748_run32.bind (run row27686Orientation.signs 9 0x63b996b860877632864063b996b864a5a653)) = box27686_15_gram748_run64 := by decide +kernel

private theorem box27686_15_gram748_run : box27686_15_gram744_right.bind (run row27686Orientation.signs 73 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081983190318031849063709183817376536372607287a184a170813270b783b08381737653637287a1708191803270847381738073765363729871a37197317031) = box27686_15_gram748_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081983190318031849063709183817376536372607287a184a170813270b783b08381737653637287a1708191803270847381738073765363729871a37197317031 box27686_15_gram748_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081 box27686_15_gram748_run32_eq (box27686_15_gram748_run64_eq))

private def box27686_15_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram748_run64 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram748_left : Option (Grid 12) := box27686_15_gram748_leftRows.map Grid.ofRows
private theorem box27686_15_gram748_left_eq : splitChild? row27686Orientation.signs box27686_15_gram748_run64 0 0 1 7 (-33254500174424) false = box27686_15_gram748_left := by decide +kernel

private def box27686_15_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram748_run64 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram748_right : Option (Grid 12) := box27686_15_gram748_rightRows.map Grid.ofRows
private theorem box27686_15_gram748_right_eq : splitChild? row27686Orientation.signs box27686_15_gram748_run64 0 0 1 7 (-33254500174424) true = box27686_15_gram748_right := by decide +kernel

private def box27686_15_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram748_left.bind (run row27686Orientation.signs 3 0x817484a1a471))).map Grid.toRows)
private def box27686_15_gram749_run0 : Option (Grid 12) := box27686_15_gram749_run0Rows.map Grid.ofRows
private theorem box27686_15_gram749_run0_eq : (box27686_15_gram748_left.bind (run row27686Orientation.signs 3 0x817484a1a471)) = box27686_15_gram749_run0 := by decide +kernel

private theorem box27686_15_gram749_run : box27686_15_gram748_left.bind (run row27686Orientation.signs 3 0x817484a1a471) = box27686_15_gram749_run0 :=
  box27686_15_gram749_run0_eq

def box27686_15_gram749 : Tree 12 := .close 3 0x817484a1a471
private theorem box27686_15_gram749_checked : box27686_15_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram748_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram749_run (by decide +kernel)

private def box27686_15_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram748_right.bind (run row27686Orientation.signs 23 0x98b0b098b062b2a1ba81ba7198319031b197608797839183817380736072763287a1b7817081a271973170316370))).map Grid.toRows)
private def box27686_15_gram750_run0 : Option (Grid 12) := box27686_15_gram750_run0Rows.map Grid.ofRows
private theorem box27686_15_gram750_run0_eq : (box27686_15_gram748_right.bind (run row27686Orientation.signs 23 0x98b0b098b062b2a1ba81ba7198319031b197608797839183817380736072763287a1b7817081a271973170316370)) = box27686_15_gram750_run0 := by decide +kernel

private theorem box27686_15_gram750_run : box27686_15_gram748_right.bind (run row27686Orientation.signs 23 0x98b0b098b062b2a1ba81ba7198319031b197608797839183817380736072763287a1b7817081a271973170316370) = box27686_15_gram750_run0 :=
  box27686_15_gram750_run0_eq

def box27686_15_gram750 : Tree 12 := .close 23 0x98b0b098b062b2a1ba81ba7198319031b197608797839183817380736072763287a1b7817081a271973170316370
private theorem box27686_15_gram750_checked : box27686_15_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram748_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram750_run (by decide +kernel)

def box27686_15_gram748 : Tree 12 := .split 73 0x63b996b860877632864063b996b864a5a65363708640608764a5a65363706073763263b996b8b193b1832173765332708640b39864a56473a653439063704387765354a1a481849063707653607270814081983190318031849063709183817376536372607287a184a170813270b783b08381737653637287a1708191803270847381738073765363729871a37197317031 1 7 (-33254500174424) box27686_15_gram749 box27686_15_gram750
private theorem box27686_15_gram748_checked : box27686_15_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram744_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram748_run box27686_15_gram748_left_eq box27686_15_gram748_right_eq box27686_15_gram749_checked box27686_15_gram750_checked

def box27686_15_gram744 : Tree 12 := .split 3 0x87a175a1a471 3 7 (99178382928233) box27686_15_gram745 box27686_15_gram748
private theorem box27686_15_gram744_checked : box27686_15_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram744_run box27686_15_gram744_left_eq box27686_15_gram744_right_eq box27686_15_gram745_checked box27686_15_gram748_checked

private def box27686_15_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram743_right.bind (run row27686Orientation.signs 2 0x857175a1))).map Grid.toRows)
private def box27686_15_gram751_run0 : Option (Grid 12) := box27686_15_gram751_run0Rows.map Grid.ofRows
private theorem box27686_15_gram751_run0_eq : (box27686_15_gram743_right.bind (run row27686Orientation.signs 2 0x857175a1)) = box27686_15_gram751_run0 := by decide +kernel

private theorem box27686_15_gram751_run : box27686_15_gram743_right.bind (run row27686Orientation.signs 2 0x857175a1) = box27686_15_gram751_run0 :=
  box27686_15_gram751_run0_eq

private def box27686_15_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram751_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram751_left : Option (Grid 12) := box27686_15_gram751_leftRows.map Grid.ofRows
private theorem box27686_15_gram751_left_eq : splitChild? row27686Orientation.signs box27686_15_gram751_run0 0 0 3 7 (99178382928233) false = box27686_15_gram751_left := by decide +kernel

private def box27686_15_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram751_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram751_right : Option (Grid 12) := box27686_15_gram751_rightRows.map Grid.ofRows
private theorem box27686_15_gram751_right_eq : splitChild? row27686Orientation.signs box27686_15_gram751_run0 0 0 3 7 (99178382928233) true = box27686_15_gram751_right := by decide +kernel

private def box27686_15_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram751_left.bind (run row27686Orientation.signs 5 0x97839830807387a17031))).map Grid.toRows)
private def box27686_15_gram752_run0 : Option (Grid 12) := box27686_15_gram752_run0Rows.map Grid.ofRows
private theorem box27686_15_gram752_run0_eq : (box27686_15_gram751_left.bind (run row27686Orientation.signs 5 0x97839830807387a17031)) = box27686_15_gram752_run0 := by decide +kernel

private theorem box27686_15_gram752_run : box27686_15_gram751_left.bind (run row27686Orientation.signs 5 0x97839830807387a17031) = box27686_15_gram752_run0 :=
  box27686_15_gram752_run0_eq

private def box27686_15_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram752_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram752_left : Option (Grid 12) := box27686_15_gram752_leftRows.map Grid.ofRows
private theorem box27686_15_gram752_left_eq : splitChild? row27686Orientation.signs box27686_15_gram752_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram752_left := by decide +kernel

private def box27686_15_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram752_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram752_right : Option (Grid 12) := box27686_15_gram752_rightRows.map Grid.ofRows
private theorem box27686_15_gram752_right_eq : splitChild? row27686Orientation.signs box27686_15_gram752_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram752_right := by decide +kernel

private def box27686_15_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram752_left.bind (run row27686Orientation.signs 31 0x917497839183817387a19871974187418490917481939783918381738073984387a184a14081437184a08490918043a791748173a0738073a471a3717031))).map Grid.toRows)
private def box27686_15_gram753_run0 : Option (Grid 12) := box27686_15_gram753_run0Rows.map Grid.ofRows
private theorem box27686_15_gram753_run0_eq : (box27686_15_gram752_left.bind (run row27686Orientation.signs 31 0x917497839183817387a19871974187418490917481939783918381738073984387a184a14081437184a08490918043a791748173a0738073a471a3717031)) = box27686_15_gram753_run0 := by decide +kernel

private theorem box27686_15_gram753_run : box27686_15_gram752_left.bind (run row27686Orientation.signs 31 0x917497839183817387a19871974187418490917481939783918381738073984387a184a14081437184a08490918043a791748173a0738073a471a3717031) = box27686_15_gram753_run0 :=
  box27686_15_gram753_run0_eq

def box27686_15_gram753 : Tree 12 := .close 31 0x917497839183817387a19871974187418490917481939783918381738073984387a184a14081437184a08490918043a791748173a0738073a471a3717031
private theorem box27686_15_gram753_checked : box27686_15_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram752_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram753_run (by decide +kernel)

private def box27686_15_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram752_right.bind (run row27686Orientation.signs 11 0x81736072632076536372607232705371437176517031))).map Grid.toRows)
private def box27686_15_gram754_run0 : Option (Grid 12) := box27686_15_gram754_run0Rows.map Grid.ofRows
private theorem box27686_15_gram754_run0_eq : (box27686_15_gram752_right.bind (run row27686Orientation.signs 11 0x81736072632076536372607232705371437176517031)) = box27686_15_gram754_run0 := by decide +kernel

private theorem box27686_15_gram754_run : box27686_15_gram752_right.bind (run row27686Orientation.signs 11 0x81736072632076536372607232705371437176517031) = box27686_15_gram754_run0 :=
  box27686_15_gram754_run0_eq

private def box27686_15_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram754_run0 0 0 1 10 (56386349537030) false).map Grid.toRows)
private def box27686_15_gram754_left : Option (Grid 12) := box27686_15_gram754_leftRows.map Grid.ofRows
private theorem box27686_15_gram754_left_eq : splitChild? row27686Orientation.signs box27686_15_gram754_run0 0 0 1 10 (56386349537030) false = box27686_15_gram754_left := by decide +kernel

private def box27686_15_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram754_run0 0 0 1 10 (56386349537030) true).map Grid.toRows)
private def box27686_15_gram754_right : Option (Grid 12) := box27686_15_gram754_rightRows.map Grid.ofRows
private theorem box27686_15_gram754_right_eq : splitChild? row27686Orientation.signs box27686_15_gram754_run0 0 0 1 10 (56386349537030) true = box27686_15_gram754_right := by decide +kernel

private def box27686_15_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram754_left.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370864064a5817380735073a653765387a185a184a150a1a08154715371645184906370983061a5a685857384738173a0738073765387a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram755_run0 : Option (Grid 12) := box27686_15_gram755_run0Rows.map Grid.ofRows
private theorem box27686_15_gram755_run0_eq : (box27686_15_gram754_left.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370864064a5817380735073a653765387a185a184a150a1a08154715371645184906370983061a5a685857384738173a0738073765387a185a175a154a1a471a371)) = box27686_15_gram755_run0 := by decide +kernel

private def box27686_15_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram755_run0.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370))).map Grid.toRows)
private def box27686_15_gram755_run32 : Option (Grid 12) := box27686_15_gram755_run32Rows.map Grid.ofRows
private theorem box27686_15_gram755_run32_eq : (box27686_15_gram755_run0.bind (run row27686Orientation.signs 32 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370)) = box27686_15_gram755_run32 := by decide +kernel

private def box27686_15_gram755_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram755_run32.bind (run row27686Orientation.signs 12 0x409898b69640864096b86487608764537632867164718490))).map Grid.toRows)
private def box27686_15_gram755_run64 : Option (Grid 12) := box27686_15_gram755_run64Rows.map Grid.ofRows
private theorem box27686_15_gram755_run64_eq : (box27686_15_gram755_run32.bind (run row27686Orientation.signs 12 0x409898b69640864096b86487608764537632867164718490)) = box27686_15_gram755_run64 := by decide +kernel

private theorem box27686_15_gram755_run : box27686_15_gram754_left.bind (run row27686Orientation.signs 76 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370864064a5817380735073a653765387a185a184a150a1a08154715371645184906370983061a5a685857384738173a0738073765387a185a175a154a1a471a371) = box27686_15_gram755_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370864064a5817380735073a653765387a185a184a150a1a08154715371645184906370983061a5a685857384738173a0738073765387a185a175a154a1a471a371 box27686_15_gram755_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370 box27686_15_gram755_run32_eq (box27686_15_gram755_run64_eq))

def box27686_15_gram755 : Tree 12 := .close 76 0x409898b69640864096b86487608764537632867164718490638761876175763263706387608761a5a65376326370864063a860876084763240816451849063709840864063a864a561a5a6858573a6537653645140516370864064a5817380735073a653765387a185a184a150a1a08154715371645184906370983061a5a685857384738173a0738073765387a185a175a154a1a471a371
private theorem box27686_15_gram755_checked : box27686_15_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram755_run (by decide +kernel)

private def box27686_15_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram754_right.bind (run row27686Orientation.signs 22 0x765363727653637240818490984080737653637287a184a164515471537184a761758173765387a175a1a471))).map Grid.toRows)
private def box27686_15_gram756_run0 : Option (Grid 12) := box27686_15_gram756_run0Rows.map Grid.ofRows
private theorem box27686_15_gram756_run0_eq : (box27686_15_gram754_right.bind (run row27686Orientation.signs 22 0x765363727653637240818490984080737653637287a184a164515471537184a761758173765387a175a1a471)) = box27686_15_gram756_run0 := by decide +kernel

private theorem box27686_15_gram756_run : box27686_15_gram754_right.bind (run row27686Orientation.signs 22 0x765363727653637240818490984080737653637287a184a164515471537184a761758173765387a175a1a471) = box27686_15_gram756_run0 :=
  box27686_15_gram756_run0_eq

private def box27686_15_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram756_run0 0 0 3 7 (93202550291247) false).map Grid.toRows)
private def box27686_15_gram756_left : Option (Grid 12) := box27686_15_gram756_leftRows.map Grid.ofRows
private theorem box27686_15_gram756_left_eq : splitChild? row27686Orientation.signs box27686_15_gram756_run0 0 0 3 7 (93202550291247) false = box27686_15_gram756_left := by decide +kernel

private def box27686_15_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram756_run0 0 0 3 7 (93202550291247) true).map Grid.toRows)
private def box27686_15_gram756_right : Option (Grid 12) := box27686_15_gram756_rightRows.map Grid.ofRows
private theorem box27686_15_gram756_right_eq : splitChild? row27686Orientation.signs box27686_15_gram756_run0 0 0 3 7 (93202550291247) true = box27686_15_gram756_right := by decide +kernel

private def box27686_15_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram756_left.bind (run row27686Orientation.signs 32 0x409898b6867396536352763296719541762196b863a861875286617597839183867382738173a6536352763287a1984063a861a5a68585735273817321738073a653635287a185a184a1408184903270864064a55273917381738073a6536072a371537170313270))).map Grid.toRows)
private def box27686_15_gram757_run0 : Option (Grid 12) := box27686_15_gram757_run0Rows.map Grid.ofRows
private theorem box27686_15_gram757_run0_eq : (box27686_15_gram756_left.bind (run row27686Orientation.signs 32 0x409898b6867396536352763296719541762196b863a861875286617597839183867382738173a6536352763287a1984063a861a5a68585735273817321738073a653635287a185a184a1408184903270864064a55273917381738073a6536072a371537170313270)) = box27686_15_gram757_run0 := by decide +kernel

private def box27686_15_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram757_run0.bind (run row27686Orientation.signs 20 0x409898b6867396536352763296719541762196b863a861875286617597839183867382738173a653))).map Grid.toRows)
private def box27686_15_gram757_run32 : Option (Grid 12) := box27686_15_gram757_run32Rows.map Grid.ofRows
private theorem box27686_15_gram757_run32_eq : (box27686_15_gram757_run0.bind (run row27686Orientation.signs 20 0x409898b6867396536352763296719541762196b863a861875286617597839183867382738173a653)) = box27686_15_gram757_run32 := by decide +kernel

private theorem box27686_15_gram757_run : box27686_15_gram756_left.bind (run row27686Orientation.signs 52 0x409898b6867396536352763296719541762196b863a861875286617597839183867382738173a6536352763287a1984063a861a5a68585735273817321738073a653635287a185a184a1408184903270864064a55273917381738073a6536072a371537170313270) = box27686_15_gram757_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409898b6867396536352763296719541762196b863a861875286617597839183867382738173a6536352763287a1984063a861a5a68585735273817321738073a653635287a185a184a1408184903270864064a55273917381738073a6536072a371537170313270 box27686_15_gram757_run0_eq (box27686_15_gram757_run32_eq)

def box27686_15_gram757 : Tree 12 := .close 52 0x409898b6867396536352763296719541762196b863a861875286617597839183867382738173a6536352763287a1984063a861a5a68585735273817321738073a653635287a185a184a1408184903270864064a55273917381738073a6536072a371537170313270
private theorem box27686_15_gram757_checked : box27686_15_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram756_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram757_run (by decide +kernel)

private def box27686_15_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram756_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978386736352763295419831637096b863a8608752868673857382738173a65376329831637063a8918386736352763287a163a8a68585735273a6537653635285a1637032708640983064a55273917381738073a6536072a37153717031))).map Grid.toRows)
private def box27686_15_gram758_run0 : Option (Grid 12) := box27686_15_gram758_run0Rows.map Grid.ofRows
private theorem box27686_15_gram758_run0_eq : (box27686_15_gram756_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978386736352763295419831637096b863a8608752868673857382738173a65376329831637063a8918386736352763287a163a8a68585735273a6537653635285a1637032708640983064a55273917381738073a6536072a37153717031)) = box27686_15_gram758_run0 := by decide +kernel

private def box27686_15_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram758_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b69675978386736352763295419831637096b863a8608752868673857382738173))).map Grid.toRows)
private def box27686_15_gram758_run32 : Option (Grid 12) := box27686_15_gram758_run32Rows.map Grid.ofRows
private theorem box27686_15_gram758_run32_eq : (box27686_15_gram758_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b69675978386736352763295419831637096b863a8608752868673857382738173)) = box27686_15_gram758_run32 := by decide +kernel

private theorem box27686_15_gram758_run : box27686_15_gram756_right.bind (run row27686Orientation.signs 52 0x63b996b8b39898b69675978386736352763295419831637096b863a8608752868673857382738173a65376329831637063a8918386736352763287a163a8a68585735273a6537653635285a1637032708640983064a55273917381738073a6536072a37153717031) = box27686_15_gram758_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b69675978386736352763295419831637096b863a8608752868673857382738173a65376329831637063a8918386736352763287a163a8a68585735273a6537653635285a1637032708640983064a55273917381738073a6536072a37153717031 box27686_15_gram758_run0_eq (box27686_15_gram758_run32_eq)

def box27686_15_gram758 : Tree 12 := .close 52 0x63b996b8b39898b69675978386736352763295419831637096b863a8608752868673857382738173a65376329831637063a8918386736352763287a163a8a68585735273a6537653635285a1637032708640983064a55273917381738073a6536072a37153717031
private theorem box27686_15_gram758_checked : box27686_15_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram756_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram758_run (by decide +kernel)

def box27686_15_gram756 : Tree 12 := .split 22 0x765363727653637240818490984080737653637287a184a164515471537184a761758173765387a175a1a471 3 7 (93202550291247) box27686_15_gram757 box27686_15_gram758
private theorem box27686_15_gram756_checked : box27686_15_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram754_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram756_run box27686_15_gram756_left_eq box27686_15_gram756_right_eq box27686_15_gram757_checked box27686_15_gram758_checked

def box27686_15_gram754 : Tree 12 := .split 11 0x81736072632076536372607232705371437176517031 1 10 (56386349537030) box27686_15_gram755 box27686_15_gram756
private theorem box27686_15_gram754_checked : box27686_15_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram752_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram754_run box27686_15_gram754_left_eq box27686_15_gram754_right_eq box27686_15_gram755_checked box27686_15_gram756_checked

def box27686_15_gram752 : Tree 12 := .split 5 0x97839830807387a17031 1 7 (-33254500174424) box27686_15_gram753 box27686_15_gram754
private theorem box27686_15_gram752_checked : box27686_15_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram751_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram752_run box27686_15_gram752_left_eq box27686_15_gram752_right_eq box27686_15_gram753_checked box27686_15_gram754_checked

private def box27686_15_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram751_right.bind (run row27686Orientation.signs 14 0xb398b7838473983191839273817387a1918032709830817380737031))).map Grid.toRows)
private def box27686_15_gram759_run0 : Option (Grid 12) := box27686_15_gram759_run0Rows.map Grid.ofRows
private theorem box27686_15_gram759_run0_eq : (box27686_15_gram751_right.bind (run row27686Orientation.signs 14 0xb398b7838473983191839273817387a1918032709830817380737031)) = box27686_15_gram759_run0 := by decide +kernel

private theorem box27686_15_gram759_run : box27686_15_gram751_right.bind (run row27686Orientation.signs 14 0xb398b7838473983191839273817387a1918032709830817380737031) = box27686_15_gram759_run0 :=
  box27686_15_gram759_run0_eq

private def box27686_15_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram759_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram759_left : Option (Grid 12) := box27686_15_gram759_leftRows.map Grid.ofRows
private theorem box27686_15_gram759_left_eq : splitChild? row27686Orientation.signs box27686_15_gram759_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram759_left := by decide +kernel

private def box27686_15_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram759_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram759_right : Option (Grid 12) := box27686_15_gram759_rightRows.map Grid.ofRows
private theorem box27686_15_gram759_right_eq : splitChild? row27686Orientation.signs box27686_15_gram759_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram759_right := by decide +kernel

private def box27686_15_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram759_left.bind (run row27686Orientation.signs 12 0x80944081847190318490917497839183817387a184a1a471))).map Grid.toRows)
private def box27686_15_gram760_run0 : Option (Grid 12) := box27686_15_gram760_run0Rows.map Grid.ofRows
private theorem box27686_15_gram760_run0_eq : (box27686_15_gram759_left.bind (run row27686Orientation.signs 12 0x80944081847190318490917497839183817387a184a1a471)) = box27686_15_gram760_run0 := by decide +kernel

private theorem box27686_15_gram760_run : box27686_15_gram759_left.bind (run row27686Orientation.signs 12 0x80944081847190318490917497839183817387a184a1a471) = box27686_15_gram760_run0 :=
  box27686_15_gram760_run0_eq

def box27686_15_gram760 : Tree 12 := .close 12 0x80944081847190318490917497839183817387a184a1a471
private theorem box27686_15_gram760_checked : box27686_15_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram759_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram760_run (by decide +kernel)

private def box27686_15_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram759_right.bind (run row27686Orientation.signs 9 0x2173765363723270b0838073607276517031))).map Grid.toRows)
private def box27686_15_gram761_run0 : Option (Grid 12) := box27686_15_gram761_run0Rows.map Grid.ofRows
private theorem box27686_15_gram761_run0_eq : (box27686_15_gram759_right.bind (run row27686Orientation.signs 9 0x2173765363723270b0838073607276517031)) = box27686_15_gram761_run0 := by decide +kernel

private theorem box27686_15_gram761_run : box27686_15_gram759_right.bind (run row27686Orientation.signs 9 0x2173765363723270b0838073607276517031) = box27686_15_gram761_run0 :=
  box27686_15_gram761_run0_eq

private def box27686_15_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram761_run0 0 0 1 10 (56386349537030) false).map Grid.toRows)
private def box27686_15_gram761_left : Option (Grid 12) := box27686_15_gram761_leftRows.map Grid.ofRows
private theorem box27686_15_gram761_left_eq : splitChild? row27686Orientation.signs box27686_15_gram761_run0 0 0 1 10 (56386349537030) false = box27686_15_gram761_left := by decide +kernel

private def box27686_15_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram761_run0 0 0 1 10 (56386349537030) true).map Grid.toRows)
private def box27686_15_gram761_right : Option (Grid 12) := box27686_15_gram761_rightRows.map Grid.ofRows
private theorem box27686_15_gram761_right_eq : splitChild? row27686Orientation.signs box27686_15_gram761_run0 0 0 1 10 (56386349537030) true = box27686_15_gram761_right := by decide +kernel

private def box27686_15_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram761_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a974978391838573527381737653607287a185a184a1b781a0817081408154715371983197319031b180b098b193a98391838173a0738073637287a175a184a1a471a371a271))).map Grid.toRows)
private def box27686_15_gram762_run0 : Option (Grid 12) := box27686_15_gram762_run0Rows.map Grid.ofRows
private theorem box27686_15_gram762_run0_eq : (box27686_15_gram761_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a974978391838573527381737653607287a185a184a1b781a0817081408154715371983197319031b180b098b193a98391838173a0738073637287a175a184a1a471a371a271)) = box27686_15_gram762_run0 := by decide +kernel

private def box27686_15_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram762_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a97497839183))).map Grid.toRows)
private def box27686_15_gram762_run32 : Option (Grid 12) := box27686_15_gram762_run32Rows.map Grid.ofRows
private theorem box27686_15_gram762_run32_eq : (box27686_15_gram762_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a97497839183)) = box27686_15_gram762_run32 := by decide +kernel

private def box27686_15_gram762_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram762_run32.bind (run row27686Orientation.signs 3 0x312032872187))).map Grid.toRows)
private def box27686_15_gram762_run64 : Option (Grid 12) := box27686_15_gram762_run64Rows.map Grid.ofRows
private theorem box27686_15_gram762_run64_eq : (box27686_15_gram762_run32.bind (run row27686Orientation.signs 3 0x312032872187)) = box27686_15_gram762_run64 := by decide +kernel

private theorem box27686_15_gram762_run : box27686_15_gram761_left.bind (run row27686Orientation.signs 67 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a974978391838573527381737653607287a185a184a1b781a0817081408154715371983197319031b180b098b193a98391838173a0738073637287a175a184a1a471a371a271) = box27686_15_gram762_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a974978391838573527381737653607287a185a184a1b781a0817081408154715371983197319031b180b098b193a98391838173a0738073637287a175a184a1a471a371a271 box27686_15_gram762_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a97497839183 box27686_15_gram762_run32_eq (box27686_15_gram762_run64_eq))

def box27686_15_gram762 : Tree 12 := .close 67 0x31203287218782b6b285b25382b6b5865286827332708640b398b29764a58073a653925382a1b78170814081645195419831973192a084906370b19761a5a685a974978391838573527381737653607287a185a184a1b781a0817081408154715371983197319031b180b098b193a98391838173a0738073637287a175a184a1a471a371a271
private theorem box27686_15_gram762_checked : box27686_15_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram762_run (by decide +kernel)

private def box27686_15_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram761_right.bind (run row27686Orientation.signs 32 0x7653637076536370b781b180b098a974b19397837653637276536372a0814081537164519831849061a5a68585738173a0738073765387a185a175a184a154a1a471a271))).map Grid.toRows)
private def box27686_15_gram763_run0 : Option (Grid 12) := box27686_15_gram763_run0Rows.map Grid.ofRows
private theorem box27686_15_gram763_run0_eq : (box27686_15_gram761_right.bind (run row27686Orientation.signs 32 0x7653637076536370b781b180b098a974b19397837653637276536372a0814081537164519831849061a5a68585738173a0738073765387a185a175a184a154a1a471a271)) = box27686_15_gram763_run0 := by decide +kernel

private def box27686_15_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram763_run0.bind (run row27686Orientation.signs 2 0x76536370))).map Grid.toRows)
private def box27686_15_gram763_run32 : Option (Grid 12) := box27686_15_gram763_run32Rows.map Grid.ofRows
private theorem box27686_15_gram763_run32_eq : (box27686_15_gram763_run0.bind (run row27686Orientation.signs 2 0x76536370)) = box27686_15_gram763_run32 := by decide +kernel

private theorem box27686_15_gram763_run : box27686_15_gram761_right.bind (run row27686Orientation.signs 34 0x7653637076536370b781b180b098a974b19397837653637276536372a0814081537164519831849061a5a68585738173a0738073765387a185a175a184a154a1a471a271) = box27686_15_gram763_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7653637076536370b781b180b098a974b19397837653637276536372a0814081537164519831849061a5a68585738173a0738073765387a185a175a184a154a1a471a271 box27686_15_gram763_run0_eq (box27686_15_gram763_run32_eq)

private def box27686_15_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram763_run32 0 0 3 7 (105154215565219) false).map Grid.toRows)
private def box27686_15_gram763_left : Option (Grid 12) := box27686_15_gram763_leftRows.map Grid.ofRows
private theorem box27686_15_gram763_left_eq : splitChild? row27686Orientation.signs box27686_15_gram763_run32 0 0 3 7 (105154215565219) false = box27686_15_gram763_left := by decide +kernel

private def box27686_15_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram763_run32 0 0 3 7 (105154215565219) true).map Grid.toRows)
private def box27686_15_gram763_right : Option (Grid 12) := box27686_15_gram763_rightRows.map Grid.ofRows
private theorem box27686_15_gram763_right_eq : splitChild? row27686Orientation.signs box27686_15_gram763_run32 0 0 3 7 (105154215565219) true = box27686_15_gram763_right := by decide +kernel

private def box27686_15_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram763_left.bind (run row27686Orientation.signs 32 0x9173978198b08073b062b29760879783763287a1b781983192a0b180637063a8b098b197a685a97497839183857381738073a6537653b06287a185a1b781a08198319031b180637032708640b098b19764a5a983978391838173a0738073a65376536072a371537170316370))).map Grid.toRows)
private def box27686_15_gram764_run0 : Option (Grid 12) := box27686_15_gram764_run0Rows.map Grid.ofRows
private theorem box27686_15_gram764_run0_eq : (box27686_15_gram763_left.bind (run row27686Orientation.signs 32 0x9173978198b08073b062b29760879783763287a1b781983192a0b180637063a8b098b197a685a97497839183857381738073a6537653b06287a185a1b781a08198319031b180637032708640b098b19764a5a983978391838173a0738073a65376536072a371537170316370)) = box27686_15_gram764_run0 := by decide +kernel

private def box27686_15_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram764_run0.bind (run row27686Orientation.signs 22 0x9173978198b08073b062b29760879783763287a1b781983192a0b180637063a8b098b197a685a97497839183))).map Grid.toRows)
private def box27686_15_gram764_run32 : Option (Grid 12) := box27686_15_gram764_run32Rows.map Grid.ofRows
private theorem box27686_15_gram764_run32_eq : (box27686_15_gram764_run0.bind (run row27686Orientation.signs 22 0x9173978198b08073b062b29760879783763287a1b781983192a0b180637063a8b098b197a685a97497839183)) = box27686_15_gram764_run32 := by decide +kernel

private theorem box27686_15_gram764_run : box27686_15_gram763_left.bind (run row27686Orientation.signs 54 0x9173978198b08073b062b29760879783763287a1b781983192a0b180637063a8b098b197a685a97497839183857381738073a6537653b06287a185a1b781a08198319031b180637032708640b098b19764a5a983978391838173a0738073a65376536072a371537170316370) = box27686_15_gram764_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x9173978198b08073b062b29760879783763287a1b781983192a0b180637063a8b098b197a685a97497839183857381738073a6537653b06287a185a1b781a08198319031b180637032708640b098b19764a5a983978391838173a0738073a65376536072a371537170316370 box27686_15_gram764_run0_eq (box27686_15_gram764_run32_eq)

def box27686_15_gram764 : Tree 12 := .close 54 0x9173978198b08073b062b29760879783763287a1b781983192a0b180637063a8b098b197a685a97497839183857381738073a6537653b06287a185a1b781a08198319031b180637032708640b098b19764a5a983978391838173a0738073a65376536072a371537170316370
private theorem box27686_15_gram764_checked : box27686_15_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram763_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram764_run (by decide +kernel)

private def box27686_15_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram763_right.bind (run row27686Orientation.signs 32 0x861086b996b86187608761758673617380739672763287a19831973192a0637086b963b960a996b8b398a6859183857381737653967287a185a1a2719831973192a063703270864064a5a983918381732173a0738073a653765364536072a971a371637153714371973170316370))).map Grid.toRows)
private def box27686_15_gram765_run0 : Option (Grid 12) := box27686_15_gram765_run0Rows.map Grid.ofRows
private theorem box27686_15_gram765_run0_eq : (box27686_15_gram763_right.bind (run row27686Orientation.signs 32 0x861086b996b86187608761758673617380739672763287a19831973192a0637086b963b960a996b8b398a6859183857381737653967287a185a1a2719831973192a063703270864064a5a983918381732173a0738073a653765364536072a971a371637153714371973170316370)) = box27686_15_gram765_run0 := by decide +kernel

private def box27686_15_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram765_run0.bind (run row27686Orientation.signs 23 0x861086b996b86187608761758673617380739672763287a19831973192a0637086b963b960a996b8b398a6859183))).map Grid.toRows)
private def box27686_15_gram765_run32 : Option (Grid 12) := box27686_15_gram765_run32Rows.map Grid.ofRows
private theorem box27686_15_gram765_run32_eq : (box27686_15_gram765_run0.bind (run row27686Orientation.signs 23 0x861086b996b86187608761758673617380739672763287a19831973192a0637086b963b960a996b8b398a6859183)) = box27686_15_gram765_run32 := by decide +kernel

private theorem box27686_15_gram765_run : box27686_15_gram763_right.bind (run row27686Orientation.signs 55 0x861086b996b86187608761758673617380739672763287a19831973192a0637086b963b960a996b8b398a6859183857381737653967287a185a1a2719831973192a063703270864064a5a983918381732173a0738073a653765364536072a971a371637153714371973170316370) = box27686_15_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x861086b996b86187608761758673617380739672763287a19831973192a0637086b963b960a996b8b398a6859183857381737653967287a185a1a2719831973192a063703270864064a5a983918381732173a0738073a653765364536072a971a371637153714371973170316370 box27686_15_gram765_run0_eq (box27686_15_gram765_run32_eq)

def box27686_15_gram765 : Tree 12 := .close 55 0x861086b996b86187608761758673617380739672763287a19831973192a0637086b963b960a996b8b398a6859183857381737653967287a185a1a2719831973192a063703270864064a5a983918381732173a0738073a653765364536072a971a371637153714371973170316370
private theorem box27686_15_gram765_checked : box27686_15_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram763_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram765_run (by decide +kernel)

def box27686_15_gram763 : Tree 12 := .split 34 0x7653637076536370b781b180b098a974b19397837653637276536372a0814081537164519831849061a5a68585738173a0738073765387a185a175a184a154a1a471a271 3 7 (105154215565219) box27686_15_gram764 box27686_15_gram765
private theorem box27686_15_gram763_checked : box27686_15_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram761_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram763_run box27686_15_gram763_left_eq box27686_15_gram763_right_eq box27686_15_gram764_checked box27686_15_gram765_checked

def box27686_15_gram761 : Tree 12 := .split 9 0x2173765363723270b0838073607276517031 1 10 (56386349537030) box27686_15_gram762 box27686_15_gram763
private theorem box27686_15_gram761_checked : box27686_15_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram759_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram761_run box27686_15_gram761_left_eq box27686_15_gram761_right_eq box27686_15_gram762_checked box27686_15_gram763_checked

def box27686_15_gram759 : Tree 12 := .split 14 0xb398b7838473983191839273817387a1918032709830817380737031 1 7 (-33254500174424) box27686_15_gram760 box27686_15_gram761
private theorem box27686_15_gram759_checked : box27686_15_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram751_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram759_run box27686_15_gram759_left_eq box27686_15_gram759_right_eq box27686_15_gram760_checked box27686_15_gram761_checked

def box27686_15_gram751 : Tree 12 := .split 2 0x857175a1 3 7 (99178382928233) box27686_15_gram752 box27686_15_gram759
private theorem box27686_15_gram751_checked : box27686_15_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram743_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram751_run box27686_15_gram751_left_eq box27686_15_gram751_right_eq box27686_15_gram752_checked box27686_15_gram759_checked

def box27686_15_gram743 : Tree 12 := .split 0 0x0 1 10 (44820424855727) box27686_15_gram744 box27686_15_gram751
private theorem box27686_15_gram743_checked : box27686_15_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram741_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram743_run box27686_15_gram743_left_eq box27686_15_gram743_right_eq box27686_15_gram744_checked box27686_15_gram751_checked

def box27686_15_gram741 : Tree 12 := .split 2 0x84934371 1 7 (-44820424855727) box27686_15_gram742 box27686_15_gram743
theorem box27686_15_gram741_checked : box27686_15_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram741_run box27686_15_gram741_left_eq box27686_15_gram741_right_eq box27686_15_gram742_checked box27686_15_gram743_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
