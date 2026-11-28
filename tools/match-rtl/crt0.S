	.section .text.init
	.globl _start
_start:
	li sp, 0x8000
	call main
1:	j 1b

/* uint32_t callb(fn, a0..a6) : appelle le code produit par le compilateur prouvé de bedrock2 (arguments a0..a6, fn en a0) ;
   ra, gp, tp, s0-s11 sont sauvegardés (le code compilé n'est pas tenu de suivre l'ABI standard pour les registres sauvegardés). */
	.globl callb
callb:
	addi sp, sp, -64
	sw ra, 0(sp)
	sw gp, 4(sp)
	sw tp, 8(sp)
	sw s0, 12(sp)
	sw s1, 16(sp)
	sw s2, 20(sp)
	sw s3, 24(sp)
	sw s4, 28(sp)
	sw s5, 32(sp)
	sw s6, 36(sp)
	sw s7, 40(sp)
	sw s8, 44(sp)
	sw s9, 48(sp)
	sw s10, 52(sp)
	sw s11, 56(sp)
	mv t0, a0
	mv a0, a1
	mv a1, a2
	mv a2, a3
	mv a3, a4
	mv a4, a5
	mv a5, a6
	mv a6, a7
	jalr ra, 0(t0)
	lw ra, 0(sp)
	lw gp, 4(sp)
	lw tp, 8(sp)
	lw s0, 12(sp)
	lw s1, 16(sp)
	lw s2, 20(sp)
	lw s3, 24(sp)
	lw s4, 28(sp)
	lw s5, 32(sp)
	lw s6, 36(sp)
	lw s7, 40(sp)
	lw s8, 44(sp)
	lw s9, 48(sp)
	lw s10, 52(sp)
	lw s11, 56(sp)
	addi sp, sp, 64
	ret
