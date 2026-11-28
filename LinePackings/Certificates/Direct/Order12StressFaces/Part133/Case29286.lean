module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Box06

/-! # Ordered-face row 29286

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29286 : CoherenceTree 12 := .split (206743370393976) (box29286_0) (.split (208221114021707) (.split (207482242207841) (box29286_1) (.split (207851678114774) (box29286_2) (box29286_3))) (.split (208959985835573) (.split (208590549928640) (box29286_4) (box29286_5)) (box29286_6)))

theorem tree29286_checked : tree29286.withAngles row29286Pattern row29286Orientation.signs row29286Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of box29286_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29286_1_checked (CoherenceTree.withAngles_split_of box29286_2_checked box29286_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29286_4_checked box29286_5_checked) box29286_6_checked)))

def case29286 : FaceCase 12 Order12.bounds tab12 where
  index := 29286
  code := ⟨"12 bcd,adef,aghi,aijkb,bHl,blg,cfK,cKE,cLd,dLk,djGH,eIJf",12,0x281401281000040005008410400404145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x87d0c25,0x559024,0x7ab9235,0x4dd634,0x755844,0x10ba5c45,0x6d1e54,0xf45a255,0x95e064,0x52463,0x8da674,0x4ea73,0xcaceca5,0x17951ab5]⟩
  orientation := row29286Orientation
  cuts := row29286Cuts
  tree := tree29286
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29286_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
