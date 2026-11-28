module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case7963 : FaceCase 12 Order12.bounds tab12 where
  index := 7963
  code := ⟨"12 bcd,ade,afg,ahb,bGij,cjk,cEIlh,dglK,eGLj,eif,fLH,gIKh",12,0x894000210010500210041008401004145,[0x8a920406,0x6730805,0x8c03,0x1c613,0x699aca16,0x56bce15,0x434abab8c28,0x3be8a231238,0x41a83,0x4a083,0x32293,0x46693,0x14bc24a5,0x138daab5,0x5a2c3,0x3acc3,0x5ded3,0x42ed3,0x56ce3,0x5e8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨12, [4, 9, 17, 22, 14], 1⟩,
    .sector ⟨12, [4, 9, 17, 22, 14], 3⟩,
    .sector ⟨12, [9, 17, 22, 14, 4], 3⟩,
    .sector ⟨18, [8, 16, 10], 2⟩,
    .sector ⟨20, [10, 23, 15], 1⟩,
    .sector ⟨20, [10, 23, 15], 2⟩,
    .fan ⟨16,8,13,23⟩,
    .fan ⟨16,18,8,13⟩]
  tree := .box (.close 7 0xb976976565b4b984b964976454b2)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case8672 : FaceCase 12 Order12.bounds tab12 where
  index := 8672
  code := ⟨"12 bcd,ade,afg,ahib,bFjk,cIEJl,clh,dgKi,dhF,eFLk,ejH,fJg",12,0x205001204000900484041000421004145,[0x22a2fa20408,0x6730805,0x8c03,0x1c613,0x1a6ae82ca18,0x56bce15,0x85c0c25,0x78a9235,0x659444,0x5dda54,0x41c63,0x3e273,0x49683,0x52483,0x2a693,0x4ea93,0x5a6a3,0x4aeb3,0xeacecc5,0x17951ed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [4, 17, 9, 19, 22], 1⟩,
    .sector ⟨10, [4, 17, 9, 19, 22], 2⟩,
    .sector ⟨10, [4, 17, 9, 19, 22], 4⟩,
    .sector ⟨10, [17, 9, 19, 22, 4], 1⟩,
    .sector ⟨10, [17, 9, 19, 22, 4], 3⟩,
    .sector ⟨12, [4, 22, 14], 2⟩,
    .sector ⟨18, [23, 20, 8, 11], 1⟩,
    .fan ⟨18,8,11,23⟩,
    .fan ⟨18,20,8,11⟩]
  tree := .box (.close 5 0xa287a2b5a8b4ba54a254)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case9923 : FaceCase 12 Order12.bounds tab12 where
  index := 9923
  code := ⟨"12 bcd,ade,afg,ahib,bijf,ceH,cHkJ,dFGKl,dle,eKG,gHLJ,hKi",12,0x8500022400021000140a1000411004145,[0x4520405,0x339699b0808,0x8c03,0x1c613,0x34aca15,0x2b64853ce18,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x859c64,0x7de274,0x12ada085,0x11bd2695,0x51ec3,0x4e8c3,0x564d3,0x3aad3,0x5aae3,0x52ef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [16, 18, 10, 2], 2⟩,
    .sector ⟨14, [6, 11, 13, 21, 22], 1⟩]
  tree := .box (.close 1 0x8053)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10157 : FaceCase 12 Order12.bounds tab12 where
  index := 10157
  code := ⟨"12 bcd,ade,afg,ahib,bijf,cek,cklHI,dJLG,dGe,eHl,flg,gkjH",12,0x524000050008100214081000411004145,[0x4520405,0x33a698b0808,0x8c03,0x1c613,0x34aca15,0x2b60893ce18,0x440c24,0x3c5234,0x651444,0x5d5a54,0x835c64,0x7b2274,0xaa5a485,0x13bd5695,0x5a8c3,0x3ecc3,0x5dcd3,0x56ed3,0x5e6e3,0x4acf3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨10, [4, 8, 20], 1⟩,
    .sector ⟨10, [8, 20, 4], 1⟩,
    .sector ⟨12, [4, 20, 22, 15, 17], 1⟩,
    .sector ⟨12, [4, 20, 22, 15, 17], 3⟩,
    .sector ⟨12, [4, 20, 22, 15, 17], 4⟩,
    .sector ⟨12, [15, 17, 4, 20, 22], 1⟩,
    .sector ⟨16, [13, 8, 6], 1⟩,
    .sector ⟨18, [8, 15, 22], 1⟩,
    .sector ⟨22, [20, 18, 15, 12], 1⟩,
    .fan ⟨22,18,15,12⟩,
    .fan ⟨22,15,12,20⟩]
  tree := .box (.close 8 0x42a7429792a6a976a476927674834382)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10406 : FaceCase 12 Order12.bounds tab12 where
  index := 10406
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckHg,cfHI,dlFG,dGje,eiLk,ejLf,hJK",12,0xa100010140101002140a1010401004145,[0x8aa20406,0x33ad38b0808,0x8c03,0x1c613,0x69aaca16,0x2b612bbce18,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0x52483,0x46693,0x4ea93,0x31ea3,0x7de8a4,0x39ab3,0xad9cb4,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [20, 15, 12, 4], 2⟩,
    .sector ⟨14, [22, 11, 13, 6], 2⟩,
    .sector ⟨16, [13, 18, 8, 6], 2⟩,
    .sector ⟨18, [16, 23, 20, 8], 1⟩,
    .fan ⟨18,20,8,16⟩,
    .fan ⟨20,8,18,23⟩]
  tree := .box (.close 6 0x86bab8a9a6b8b6a8a6b4b8a4)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10592 : FaceCase 12 Order12.bounds tab12 where
  index := 10592
  code := ⟨"12 bcd,ade,afg,ahib,bijk,cklH,cHI,dLFG,dGje,eilk,ejlf,fkjH",12,0x5210010140101002140a1000401004145,[0x8aa20406,0x33af38b0808,0x8c03,0x1c613,0x69aaca16,0x2b612b3ce18,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x835c64,0x7b2274,0x4a083,0x52483,0x46693,0x4ea93,0x5a8a3,0x3eca3,0x5dcb3,0x56eb3,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨14, [6, 23, 11, 13], 1⟩,
    .sector ⟨14, [6, 23, 11, 13], 2⟩,
    .sector ⟨16, [6, 13, 18, 8], 2⟩,
    .sector ⟨16, [6, 13, 18, 8], 3⟩,
    .sector ⟨18, [16, 22, 20, 8], 1⟩,
    .sector ⟨20, [8, 18, 22, 10], 3⟩,
    .fan ⟨18,22,20,8⟩,
    .fan ⟨18,20,8,16⟩,
    .fan ⟨22,10,20,18⟩]
  tree := .box (.close 9 0x80b5b0844031439585ba85b954b9b8a4b083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10602 : FaceCase 12 Order12.bounds tab12 where
  index := 10602
  code := ⟨"12 bcd,ade,afg,ahib,bijk,cklHg,cfHI,dLFG,dGje,eil,elf,fkjH",12,0x5210000140101002140a1010401004145,[0x8aa20406,0x33af38b0808,0x8c03,0x1c613,0x69aaca16,0x2b612b3ce18,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0xa5a484,0x46693,0x9dea94,0x31ea3,0x5a8a3,0x3eca3,0x39ab3,0x5dcb3,0x56eb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨8, [16, 18, 20, 2], 2⟩,
    .sector ⟨10, [4, 20, 22, 15, 12], 1⟩,
    .sector ⟨10, [20, 22, 15, 12, 4], 3⟩,
    .sector ⟨12, [4, 10, 15, 17], 3⟩,
    .sector ⟨12, [10, 15, 17, 4], 2⟩,
    .sector ⟨18, [16, 22, 8], 1⟩,
    .fan ⟨12,4,10,15⟩,
    .fan ⟨14,23,11,13⟩,
    .fan ⟨22,15,10,20⟩]
  tree := .box (.close 9 0xa68787a6a786873287b6b8a582a5a675a275)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10603 : FaceCase 12 Order12.bounds tab12 where
  index := 10603
  code := ⟨"12 bcd,ade,afg,ahib,bijk,cklHg,cfHI,dLFG,dGje,eilk,ejf,fjH",12,0x1210010140101002140a1010401004145,[0x8aa20406,0x33af38b0808,0x8c03,0x1c613,0x69aaca16,0x2b612b3ce18,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0x52483,0x46693,0x4ea93,0x31ea3,0xb4a8a4,0x3eca3,0x39ab3,0x5dcb3,0xaceeb4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨10, [20, 22, 15, 12, 4], 1⟩,
    .sector ⟨10, [20, 22, 15, 12, 4], 2⟩,
    .sector ⟨10, [20, 22, 15, 12, 4], 3⟩,
    .sector ⟨14, [6, 23, 11, 13], 2⟩,
    .sector ⟨16, [6, 13, 18, 8], 2⟩,
    .sector ⟨18, [16, 22, 20, 8], 1⟩,
    .fan ⟨14,23,11,13⟩,
    .fan ⟨18,20,8,16⟩]
  tree := .box (.close 8 0x613063a7638787a6a39887b6b8a6a375)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10604 : FaceCase 12 Order12.bounds tab12 where
  index := 10604
  code := ⟨"12 bcd,ade,afg,ahib,bijk,cklHg,cfHI,dLFG,dGje,eilk,ejlf,fkjH",12,0x5210010140101002140a1010401004145,[0x8aa20406,0x33af38b0808,0x8c03,0x1c613,0x69aaca16,0x2b612b3ce18,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0x52483,0x46693,0x4ea93,0x31ea3,0x5a8a3,0x3eca3,0x39ab3,0x5dcb3,0x56eb3,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨12, [10, 15, 17, 4], 2⟩,
    .sector ⟨16, [13, 18, 8, 6], 2⟩,
    .sector ⟨18, [16, 22, 20, 8], 1⟩,
    .fan ⟨14,23,11,13⟩,
    .fan ⟨18,20,8,16⟩,
    .fan ⟨20,8,18,22⟩]
  tree := .box (.close 3 0xba85b894b864)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10611 : FaceCase 12 Order12.bounds tab12 where
  index := 10611
  code := ⟨"12 bcd,ade,afg,ahib,bijk,cklg,cfHI,dLG,dGje,eilk,ejlf,fkjH",12,0x521001014010100214081010401004145,[0x8aa20406,0x33af38b0808,0x8c03,0x1c613,0x69aaca16,0x2b612b3ce18,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0x52483,0x46693,0x4ea93,0x5a8a3,0x63eca4,0xbb9ab4,0x56eb3,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨12, [10, 15, 17, 4], 2⟩,
    .sector ⟨18, [16, 22, 20, 8], 1⟩,
    .fan ⟨18,20,8,16⟩,
    .fan ⟨20,8,18,22⟩]
  tree := .box (.close 4 0xb498b8a5ba85b8a4)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10768 : FaceCase 12 Order12.bounds tab12 where
  index := 10768
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,ceH,cHK,dFGl,dje,eilk,ejlG,hkj",12,0x5100010840101000140a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x10959c65,0xfbce275,0x4a083,0x52483,0x46693,0x4ea93,0xaddec4,0x75a8d4,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 4⟩,
    .sector ⟨8, [20, 10, 2, 16, 18], 1⟩,
    .sector ⟨10, [8, 15, 4], 1⟩,
    .sector ⟨20, [18, 22, 13, 8], 2⟩,
    .sector ⟨22, [14, 20, 18], 1⟩,
    .sector ⟨22, [14, 20, 18], 2⟩,
    .fan ⟨18,20,8,16⟩]
  tree := .box (.close 5 0xa976a78497a187a1a751)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10771 : FaceCase 12 Order12.bounds tab12 where
  index := 10771
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,ceH,cHlK,dFGL,dje,eiL,eLG,gHJK",12,0xa240000840101000140a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x1095dc65,0xfb4e275,0x4a083,0xa5e484,0x46693,0x9daa94,0x59ec3,0x56cc3,0x5e8d3,0x3aed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨10, [8, 15, 4], 1⟩,
    .sector ⟨22, [15, 19, 21, 12], 1⟩,
    .sector ⟨22, [19, 21, 12, 15], 1⟩,
    .fan ⟨22,21,12,15⟩]
  tree := .box (.close 2 0xa7919741)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
