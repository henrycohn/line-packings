module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case17886 : FaceCase 12 Order12.bounds tab12 where
  index := 17886
  code := ⟨"12 bcd,adef,afg,aheb,bdhi,bjkc,clh,dgJe,eJKL,fHIk,fjIl,gkI",12,0x484001810028400010045000401444145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x20c23,0x549edbc1028,0x1d233,0x4c6cc74d638,0xcb51445,0xbadda55,0x21c63,0x3d273,0x84dc84,0x7ca294,0x524a3,0x4eab3,0x56703,0x5eb03,0x4a913,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 14, 8, 2], 1⟩,
    .sector ⟨10, [2, 18, 20, 4], 2⟩,
    .sector ⟨16, [8, 19, 21, 23], 2⟩,
    .sector ⟨18, [15, 17, 20, 10], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,14⟩]
  tree := .box (.close 6 0xa470a740a0747043a0417041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case17924 : FaceCase 12 Order12.bounds tab12 where
  index := 17924
  code := ⟨"12 bcd,adef,afg,aheb,bdhij,bklc,clh,dgKie,ehKj,eiL,fHI,fJg",12,0x205000a10010100410045000401444145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x20c23,0x551edbc9028,0x1d233,0x4cecc755638,0x659444,0x5dda54,0x21c63,0x3d273,0x41c83,0x4a083,0x3e293,0x46693,0x169c68a5,0x1584aeb5,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 14, 16, 18], 4⟩,
    .sector ⟨8, [6, 14, 16, 18, 2], 3⟩,
    .sector ⟨10, [2, 20, 22, 4], 2⟩,
    .sector ⟨12, [22, 14, 4], 1⟩,
    .sector ⟨20, [10, 15, 17], 1⟩,
    .sector ⟨22, [10, 19, 12], 1⟩,
    .fan ⟨8,2,6,14⟩,
    .fan ⟨16,18,8,14⟩]
  tree := .box (.close 3 0x975375b19531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case17925 : FaceCase 12 Order12.bounds tab12 where
  index := 17925
  code := ⟨"12 bcd,adef,afg,aheb,bdhij,bklc,clih,dge,egK,eKL,fIJ,fJg",12,0x205002810000100110045000401444145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x20c23,0x5522dbc9028,0x1d233,0x4cecc855638,0x659444,0x5dda54,0x21c63,0x3d273,0x831c84,0x956084,0x7b6294,0x8d2694,0xb4e8a4,0xacaeb4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨8, [2, 6, 14, 16, 18], 3⟩,
    .sector ⟨8, [2, 6, 14, 16, 18], 4⟩,
    .sector ⟨8, [16, 18, 2, 6, 14], 1⟩,
    .sector ⟨10, [2, 20, 22, 4], 2⟩,
    .sector ⟨12, [22, 16, 14, 4], 1⟩,
    .sector ⟨12, [22, 16, 14, 4], 2⟩,
    .sector ⟨12, [16, 14, 4, 22], 1⟩,
    .fan ⟨8,2,6,14⟩]
  tree := .box (.close 2 0xb981b871)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case17926 : FaceCase 12 Order12.bounds tab12 where
  index := 17926
  code := ⟨"12 bcd,adef,afg,aheb,bdhij,bklc,clih,dgie,ehgK,eKL,fIJ,fJg",12,0x205002810000100510045000401444145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x20c23,0x5522dbc9028,0x1d233,0x4cecc855638,0x659444,0x5dda54,0x21c63,0x3d273,0x41c83,0x956084,0x3e293,0x8d2694,0xb4e8a4,0xacaeb4,0x3a0c3,0x45ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨8, [2, 6, 14, 16, 18], 3⟩,
    .sector ⟨10, [2, 20, 22, 4], 2⟩,
    .sector ⟨12, [22, 16, 14, 4], 1⟩,
    .sector ⟨12, [22, 16, 14, 4], 2⟩,
    .sector ⟨20, [10, 17, 19], 1⟩,
    .fan ⟨8,2,6,14⟩]
  tree := .box (.close 3 0xb781b871b851)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case18517 : FaceCase 12 Order12.bounds tab12 where
  index := 18517
  code := ⟨"12 bcd,adef,afg,ahib,bGjkl,blc,cEJh,dgJ,dKL,eGHk,ejI,eIf",12,0x8140180400a100004041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x434abbc0c28,0x559024,0x3c6ca231238,0x4dd634,0x10acdc65,0xf952275,0x49a83,0x52483,0xb46884,0x32693,0x4ea93,0xac2e94,0x3a6c3,0x49ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨8, [2, 13, 18, 20, 22], 1⟩,
    .sector ⟨14, [6, 12, 19], 1⟩]
  tree := .box (.close 1 0x6531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case18518 : FaceCase 12 Order12.bounds tab12 where
  index := 18518
  code := ⟨"12 bcd,adef,afg,ahib,bGjkl,blc,cEJh,dgJ,dKL,eGHk,ejIl,ekIf",12,0x48140180400a100004041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x434abbc0c28,0x559024,0x3c6ca231238,0x4dd634,0x10acdc65,0xf952275,0x49a83,0x52483,0x5a883,0x32693,0x4ea93,0x56e93,0x3a6c3,0x49ed3,0x5eb03,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨8, [2, 13, 18, 20, 22], 1⟩,
    .sector ⟨14, [6, 12, 19], 1⟩]
  tree := .box (.close 1 0x6531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case18519 : FaceCase 12 Order12.bounds tab12 where
  index := 18519
  code := ⟨"12 bcd,adef,afg,ahib,bGjkl,blc,cEh,dgJ,dKL,eHk,ejIl,ekIf",12,0x481401804008100004041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x434abbc0c28,0x559024,0x3c6ca231238,0x4dd634,0x10acdc65,0xf952275,0x93da84,0x52483,0x5a883,0x63a694,0x4ea93,0x56e93,0x5eb03,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨8, [2, 13, 18, 20, 22], 1⟩,
    .sector ⟨14, [6, 12, 19], 1⟩]
  tree := .box (.close 1 0x6531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case18891 : FaceCase 12 Order12.bounds tab12 where
  index := 18891
  code := ⟨"12 bcd,adef,afg,ahib,bij,bkc,cklHI,dJLG,dGe,eHl,flg,gkjH",12,0x524000050008100214081000401404145,[0x228404,0x33a698b0808,0x8c03,0x1c613,0x1aca14,0x2b60893ce18,0x440c24,0x154b49026,0x3c5234,0x133bd5636,0x651444,0x5d5a54,0x835c64,0x7b2274,0x5a8c3,0x3ecc3,0x5dcd3,0x56ed3,0x5e6e3,0x4acf3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨12, [4, 20, 22, 15, 17], 2⟩,
    .sector ⟨12, [4, 20, 22, 15, 17], 4⟩,
    .sector ⟨12, [22, 15, 17, 4, 20], 2⟩,
    .sector ⟨14, [6, 19, 23, 13], 2⟩,
    .sector ⟨20, [10, 22, 12], 1⟩]
  tree := .box (.close 4 0xb56265bab53232b8)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case19032 : FaceCase 12 Order12.bounds tab12 where
  index := 19032
  code := ⟨"12 bcd,adef,afg,ahib,bij,bklc,clJh,dgJK,dKLe,eLGH,fHI,fIJg",12,0x285000a1000a100014041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x440c24,0x1547c9026,0x3c5234,0x133755636,0x659444,0x5dda54,0x855c64,0x7d2274,0x95e084,0x8da694,0xb468a4,0xac2eb4,0x3a6c3,0x4ecc3,0x49ed3,0x5e4d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨12, [4, 22, 19, 14], 2⟩,
    .sector ⟨14, [6, 12, 19, 21], 2⟩,
    .sector ⟨22, [10, 17, 19, 12], 2⟩]
  tree := .box (.close 3 0x532121303295)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case19744 : FaceCase 12 Order12.bounds tab12 where
  index := 19744
  code := ⟨"12 bcd,adef,afg,ahib,bjk,bkc,clh,dgK,dLj,eiLk,ejLHf,gIJK",12,0xa84001214010100004041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x8940c25,0x551024,0x78cd235,0x4d5634,0x65a277d1448,0x5d5c685da58,0x52483,0x4ea93,0x756cc4,0xbd1ed4,0x4af03,0x5a713,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨14, [6, 12, 21], 2⟩,
    .sector ⟨16, [6, 23, 18], 1⟩,
    .sector ⟨16, [6, 23, 18], 2⟩,
    .sector ⟨20, [18, 23, 15, 10, 8], 3⟩,
    .sector ⟨20, [23, 15, 10, 8, 18], 1⟩,
    .sector ⟨20, [23, 15, 10, 8, 18], 2⟩,
    .sector ⟨20, [15, 10, 8, 18, 23], 1⟩]
  tree := .box (.close 4 0x53b993b593a5b375)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case19832 : FaceCase 12 Order12.bounds tab12 where
  index := 19832
  code := ⟨"12 bcd,adef,afg,ahib,bjk,bklc,clJh,dgJ,dJK,eLGHI,eIf,fJg",12,0x20500081402a100004041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x44aebac0c28,0x551024,0x3c68ab4d238,0x4d5634,0x659444,0x5dda54,0x84dc64,0x7ca274,0xa46484,0x9c2a94,0x3a6c3,0x4ecc3,0x49ed3,0x5e4d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨10, [2, 20, 22, 4], 2⟩,
    .sector ⟨18, [8, 23, 13, 15, 17], 4⟩,
    .sector ⟨18, [23, 13, 15, 17, 8], 2⟩,
    .sector ⟨18, [23, 13, 15, 17, 8], 3⟩]
  tree := .box (.close 2 0xb8718140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case19837 : FaceCase 12 Order12.bounds tab12 where
  index := 19837
  code := ⟨"12 bcd,adef,afg,ahib,bjk,bklc,clJh,dgJi,dhJK,eGHI,eIlf,fkg",12,0x40500081402a100404041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x449b7ac0c28,0x551024,0x3c69664d238,0x4d5634,0x659444,0x5dda54,0x41c63,0x3e273,0xa46484,0x9c2a94,0x5a8a3,0x56eb3,0x3a6c3,0x49ed3,0x426e3,0x4a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨10, [2, 20, 22, 4], 2⟩,
    .sector ⟨12, [22, 19, 14, 4], 2⟩,
    .sector ⟨18, [8, 13, 15, 17], 2⟩,
    .sector ⟨20, [8, 17, 22, 10], 2⟩]
  tree := .box (.close 1 0xb741)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
