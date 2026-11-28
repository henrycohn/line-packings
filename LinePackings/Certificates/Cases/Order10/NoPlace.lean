module

public import LinePackings.Certificates.Map.GramPlaceSound
public import LinePackings.Certificates.Cases.Order10.NoPlaceBatch0
public import LinePackings.Certificates.Cases.Order10.NoPlaceBatch1
public import LinePackings.Certificates.Cases.Order10.NoPlaceBatch2
public import LinePackings.Certificates.Cases.Order10.NoPlaceBatch3
public import LinePackings.Certificates.Cases.Order10.NoPlaceBatch4
public import LinePackings.Certificates.Cases.Order10.NoPlaceBatch5

/-! # Checked NoPlace certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace NoPlaceRows10

def rows0 : List Nat :=
  NoPlaceBatch0.idx0

theorem sound0 : ∀ i ∈ rows0, GramNoPlace gpar10 10 (entry tab10 i) :=
  (gramQXChunk_sound NoPlaceBatch0.ok0)

def rows1 : List Nat :=
  NoPlaceBatch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramNoPlace gpar10 10 (entry tab10 i) :=
  (gramQXChunk_sound NoPlaceBatch1.ok0)

def rows2 : List Nat :=
  NoPlaceBatch2.idx0

theorem sound2 : ∀ i ∈ rows2, GramNoPlace gpar10 10 (entry tab10 i) :=
  (gramQXChunk_sound NoPlaceBatch2.ok0)

def rows3 : List Nat :=
  NoPlaceBatch3.idx0

theorem sound3 : ∀ i ∈ rows3, GramNoPlace gpar10 10 (entry tab10 i) :=
  (gramQXChunk_sound NoPlaceBatch3.ok0)

def rows4 : List Nat :=
  NoPlaceBatch4.idx0

theorem sound4 : ∀ i ∈ rows4, GramNoPlace gpar10 10 (entry tab10 i) :=
  (gramQXChunk_sound NoPlaceBatch4.ok0)

def rows5 : List Nat :=
  NoPlaceBatch5.idx0

theorem sound5 : ∀ i ∈ rows5, GramNoPlace gpar10 10 (entry tab10 i) :=
  (gramQXChunk_sound NoPlaceBatch5.ok0)

end NoPlaceRows10

def noplaceIdx10 : List Nat :=
  ((NoPlaceRows10.rows0 ++ (NoPlaceRows10.rows1 ++ NoPlaceRows10.rows2)) ++ (NoPlaceRows10.rows3 ++ (NoPlaceRows10.rows4 ++ NoPlaceRows10.rows5)))

theorem noplace10 : ∀ i ∈ noplaceIdx10, GramNoPlace gpar10 10 (entry tab10 i) :=
  (forall_append (forall_append NoPlaceRows10.sound0
    (forall_append NoPlaceRows10.sound1
    NoPlaceRows10.sound2))
    (forall_append NoPlaceRows10.sound3
    (forall_append NoPlaceRows10.sound4
    NoPlaceRows10.sound5)))

end LinePackings.Certificates.Map
